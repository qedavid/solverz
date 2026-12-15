# xeng.py: exact second engine for "all alpha in Z[zeta_M] with alpha * conj(alpha) = n".
# Own code (brief 4, 2026-11-16); shares nothing with scratch/ideator/2026-11-15-ant/eng.
# Exactness: every "nothing was missed" step is integer arithmetic (Python ints):
#   - the lattices are integer kernels / congruence lattices built with exact Euclid steps,
#   - the enumeration is Fincke-Pohst on the integral LDL^T form (Cohen, Alg. 2.6.7 quantities),
#   - floating point is used only to *choose* unimodular row operations (LLL); the operations themselves are applied
#     to the exact integer basis, so a bad float can only make the enumeration slower, never incomplete.
# Primes above q are handled by exact valuations (Hensel-lifted factors, pi-adic digits for ramified q), not by
# cofactor multiplication.
import math, random, itertools
from math import gcd, isqrt
from fractions import Fraction
from functools import lru_cache
import numpy as np

class Cap(Exception):
    pass
class Timeout(Exception):
    pass
DEADLINE = None            # time.time() value; checked inside the enumeration
import time as _time

# ----------------------------------------------------------------------------- small number theory
def prime_factors(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

def valuation(n, q):
    e = 0
    while n % q == 0: n //= q; e += 1
    return e

def euler_phi(n):
    r = n
    for p in prime_factors(n): r = r // p * (p - 1)
    return r

def units(M):
    return [t for t in range(1, M + 1) if gcd(t, M) == 1]

def mult_order(a, m):
    if m == 1: return 1
    o, x = 1, a % m
    while x != 1: x = x * a % m; o += 1
    return o

# ----------------------------------------------------------------------------- integer polynomials (low degree first)
def _pdiv_monic(a, b):
    """Quotient and remainder of integer polynomials, b monic."""
    a = list(a); db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    for i in range(len(a) - db - 1, -1, -1):
        c = a[i + db]
        q[i] = c
        if c:
            for j in range(db + 1): a[i + j] -= c * b[j]
    return q, a[:db]

@lru_cache(None)
def cyclo(n):
    num = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            num, r = _pdiv_monic(num, cyclo(d))
            assert not any(r)
    return tuple(num)

# polynomials mod q
def _trim(a):
    while a and a[-1] == 0: a.pop()
    return a
def pm_mul(a, b, q):
    if not a or not b: return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): out[i + j] = (out[i + j] + x * y) % q
    return _trim(out)
def pm_divmod(a, b, q):
    a = [x % q for x in a]; _trim(a)
    inv = pow(b[-1], -1, q); db = len(b) - 1
    quo = [0] * max(0, len(a) - db)
    for i in range(len(a) - db - 1, -1, -1):
        c = a[i + db] * inv % q
        quo[i] = c
        if c:
            for j in range(db + 1): a[i + j] = (a[i + j] - c * b[j]) % q
    return _trim(quo), _trim(a[:db])
def pm_sub(a, b, q):
    n = max(len(a), len(b))
    return _trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)])
def pm_monic(a, q):
    if not a: return a
    inv = pow(a[-1], -1, q)
    return [x * inv % q for x in a]
def pm_gcd(a, b, q):
    a, b = _trim([x % q for x in a]), _trim([x % q for x in b])
    while b: a, b = b, pm_divmod(a, b, q)[1]
    return pm_monic(a, q)
def pm_inverse(a, f, q):
    """Inverse of a modulo (f, q), f monic irreducible or at least coprime to a."""
    r0, r1 = list(f), pm_divmod(a, f, q)[1]
    t0, t1 = [], [1]
    while r1:
        qq, r2 = pm_divmod(r0, r1, q)
        r0, r1 = r1, r2
        t0, t1 = t1, pm_sub(t0, pm_mul(qq, t1, q), q)
    assert len(r0) == 1, 'not coprime'
    inv = pow(r0[0], -1, q)
    return pm_divmod([x * inv % q for x in t0], f, q)[1]
def pm_powmod(a, e, f, q):
    r, b = [1], pm_divmod(a, f, q)[1]
    while e:
        if e & 1: r = pm_divmod(pm_mul(r, b, q), f, q)[1]
        b = pm_divmod(pm_mul(b, b, q), f, q)[1]; e >>= 1
    return r

def factor_cyclo_mod(m, q):
    """Monic irreducible factors of Phi_m mod q (q prime, q does not divide m), by the trace map on random elements."""
    assert m % q != 0
    Phi = [c % q for c in cyclo(m)]
    f = mult_order(q, m)
    facs = [Phi]
    rng = random.Random(1000003 * m + q)
    guard = 0
    while any(len(F) - 1 > f for F in facs):
        guard += 1; assert guard < 2000
        r = _trim([rng.randrange(q) for _ in range(len(Phi) - 1)])
        if len(r) < 2: continue
        T, cur = [], pm_divmod(r, Phi, q)[1]
        for _ in range(f):
            T = pm_sub(T, [(-x) % q for x in cur], q)       # T += cur
            cur = pm_powmod(cur, q, Phi, q)
        new = []
        for F in facs:
            if len(F) - 1 == f: new.append(F); continue
            rest = F
            for s in range(q):
                if len(rest) - 1 == f: break
                g = pm_gcd(rest, pm_sub(pm_divmod(T, rest, q)[1], [s], q), q) if True else None
                if 1 < len(g) < len(rest):
                    new.append(g); rest = pm_monic(pm_divmod(rest, g, q)[0], q)
            new.append(rest)
        facs = new
    prod = [1]
    for F in facs: prod = pm_mul(prod, F, q)
    assert prod == Phi and all(len(F) - 1 == f for F in facs)
    return sorted(facs)

def hensel_lift(Phi, f, q, m):
    """Monic F = f mod q with F | Phi mod q^m (Phi monic integer, f a simple factor mod q)."""
    if len(f) - 1 == len(Phi) - 1:
        return [c % q ** m for c in Phi]
    g = pm_divmod([c % q for c in Phi], f, q)[0]
    t = pm_inverse(g, f, q)
    F = list(f)
    for j in range(1, m):
        _, r = _pdiv_monic(Phi, F)
        assert all(x % q ** j == 0 for x in r)
        e = [(x // q ** j) % q for x in r]
        delta = pm_divmod(pm_mul(t, e, q), f, q)[1]
        delta = delta + [0] * (len(F) - len(delta))
        F = [(F[i] + q ** j * delta[i]) % q ** (j + 1) for i in range(len(F))]
    _, r = _pdiv_monic(Phi, F)
    assert all(x % q ** m == 0 for x in r)
    return F

# ----------------------------------------------------------------------------- Z[zeta_M]
class Ring:
    _cache = {}
    @staticmethod
    def get(M):
        if M not in Ring._cache: Ring._cache[M] = Ring(M)
        return Ring._cache[M]
    def __init__(self, M):
        self.M = M; Phi = cyclo(M); d = self.d = len(Phi) - 1
        pw, cur = [], [1] + [0] * (d - 1)
        for _ in range(M):
            pw.append(tuple(cur))
            top = cur[-1]; cur = [0] + cur[:-1]
            if top: cur = [c - top * p for c, p in zip(cur, Phi[:d])]
        assert tuple(cur) == pw[0]
        self.pw = pw
        self.PW = np.array(pw, dtype=np.int64)                       # (M, d): zeta^k reduced
        self.units = units(M)
        tr = []
        for k in range(M):
            s = [0] * d
            for t in self.units:
                for i, x in enumerate(pw[k * t % M]): s[i] += x
            assert not any(s[1:])
            tr.append(s[0])
        self.tr = tr                                                  # Tr(zeta^k), computed, not from a formula
        self.G = [[tr[(i - j) % M] for j in range(d)] for i in range(d)]   # Tr(x conj(y)) on the power basis
        self.CONJ = self.sigma_matrix(M - 1 if M > 1 else 1)
        self.CONJ64 = np.array(self.CONJ, dtype=np.int64)
    def sigma_matrix(self, t):
        """Rows: sigma_t(zeta^i); x @ S = sigma_t(x)."""
        return [list(self.pw[i * t % self.M]) for i in range(self.d)]
    def mul(self, a, b):
        c = [0] * self.d
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        r = self.pw[(i + j) % self.M]; xy = x * y
                        for t in range(self.d):
                            if r[t]: c[t] += xy * r[t]
        return c
    def mul_matrix(self, g):
        """Rows: zeta^i * g; x @ Mg = x * g."""
        rows = []
        for i in range(self.d):
            e = [0] * self.d; e[i] = 1
            rows.append(self.mul(e, g))
        return rows
    def sigma(self, a, t):
        c = [0] * self.d
        for i, x in enumerate(a):
            if x:
                r = self.pw[i * t % self.M]
                for j in range(self.d): c[j] += x * r[j]
        return c
    def is_norm(self, a, n):
        """a * conj(a) == n, exactly (int64 is exact here: the entries are checked to be small)."""
        a = np.array(a, dtype=np.int64)
        assert np.abs(a).max() < (1 << 20)
        b = a @ self.CONJ64
        c = np.convolve(a, b)
        e = np.zeros(self.M, dtype=np.int64)
        np.add.at(e, np.arange(len(c)) % self.M, c)
        r = e @ self.PW
        return int(r[0]) == n and not r[1:].any()
    def roots_of_unity(self):
        """Index a in Z/mu (mu = M if M even, 2M if M odd): root[a] = g^a, g = zeta (M even) or -zeta (M odd)."""
        M = self.M
        if M % 2 == 0: out = [self.pw[a] for a in range(M)]
        else: out = [tuple((-1) ** a * x for x in self.pw[a % M]) for a in range(2 * M)]
        assert len(set(out)) == len(out)
        return out
    def root_matrix(self, a):
        """int64 (d, d): x @ m = x * root[a]."""
        M = self.M
        sg = 1 if M % 2 == 0 else (-1) ** a
        return sg * self.PW[(np.arange(self.d) + a) % M]

# ----------------------------------------------------------------------------- exact integer linear algebra
def xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0: a, x0, y0 = -a, -x0, -y0
    return a, x0, y0

def left_kernel(A):
    """Z-basis of {x in Z^r : x A = 0} (A: r rows). Unimodular row reduction of [A | I]; the kernel is saturated.
    Pivot = the row with the smallest nonzero entry in the column (keeps the numbers small); exact in any case."""
    r = len(A); c = len(A[0]) if r else 0
    W = [list(A[i]) + [1 if j == i else 0 for j in range(r)] for i in range(r)]
    top = 0
    for col in range(c):
        if DEADLINE is not None and _time.time() > DEADLINE: raise Timeout()
        while True:
            nz = [i for i in range(top, r) if W[i][col] != 0]
            if len(nz) <= 1: break
            piv = min(nz, key=lambda i: (abs(W[i][col]), sum(1 for x in W[i] if x)))
            a = W[piv][col]; wp = W[piv]
            for i in nz:
                if i == piv: continue
                f = W[i][col] // a
                if f: W[i] = [y - f * x if x else y for x, y in zip(wp, W[i])]
        nz = [i for i in range(top, r) if W[i][col] != 0]
        if nz:
            W[top], W[nz[0]] = W[nz[0]], W[top]; top += 1
    ker = [w[c:] for w in W[top:]]
    assert all(not any(w[:c]) for w in W[top:])
    return echelon_rows(ker)

def echelon_rows(B):
    """Row-echelon Z-basis of the same lattice (Hermite form, entries above the pivots reduced): keeps the numbers small."""
    B = [list(b) for b in B if any(b)]
    if not B: return B
    m = len(B[0]); top = 0; piv_cols = []
    for col in range(m):
        piv = None
        for i in range(top, len(B)):
            if B[i][col] == 0: continue
            if piv is None: piv = i; continue
            a, b = B[piv][col], B[i][col]
            g, s, t = xgcd(a, b)
            ag, bg = a // g, b // g
            B[piv], B[i] = [s * x + t * y for x, y in zip(B[piv], B[i])], [ag * y - bg * x for x, y in zip(B[piv], B[i])]
        if piv is not None:
            B[top], B[piv] = B[piv], B[top]
            if B[top][col] < 0: B[top] = [-x for x in B[top]]
            for i in range(top):
                f = B[i][col] // B[top][col]
                if f: B[i] = [x - f * y for x, y in zip(B[i], B[top])]
            piv_cols.append(col); top += 1
            if top == len(B): break
    assert top == len(B)
    return B

def congruence_lattice(k, cols, N):
    """Upper triangular Z-basis (rows) of {y in Z^k : sum_i y_i col[i] = 0 mod N for every col}; cols are length-k."""
    W = [[1 if j == i else 0 for j in range(k)] for i in range(k)]         # lattice = span(W) + N Z^k
    for col in cols:
        v = [sum(w[i] * col[i] for i in range(k)) % N for w in W]
        piv = None
        for i in range(len(W)):
            if v[i] == 0: continue
            if piv is None: piv = i; continue
            a, b = v[piv], v[i]
            g, s, t = xgcd(a, b)
            ag, bg = a // g, b // g
            W[piv], W[i] = [(s * x + t * y) % N for x, y in zip(W[piv], W[i])], [(ag * y - bg * x) % N for x, y in zip(W[piv], W[i])]
            v[piv], v[i] = g, 0
        if piv is not None:
            f = N // gcd(v[piv], N)
            W[piv] = [(f * x) % N for x in W[piv]]
    # triangular basis of span(W) + N Z^k
    pool = [w for w in W if any(w)]
    T = []
    for c in range(k):
        rows = [w for w in pool if w[c] % N]
        rest = [w for w in pool if not (w[c] % N)]
        p = [0] * k; p[c] = N
        for w in rows:
            a, b = p[c], w[c]
            g, s, t = xgcd(a, b)
            ag, bg = a // g, b // g
            p, w2 = [s * x + t * y for x, y in zip(p, w)], [ag * y - bg * x for x, y in zip(p, w)]
            assert w2[c] == 0
            w2 = [x % N for x in w2]
            if any(w2): rest.append(w2)
        p = [p[j] if j <= c else p[j] % N for j in range(k)]
        assert all(p[j] == 0 for j in range(c)) and p[c] > 0 and N % p[c] == 0
        T.append(p)
        pool = rest
    assert not pool
    return T

def gram(B, G):
    """B G B^T, exact (Python ints)."""
    BG = [[sum(b[t] * G[t][j] for t in range(len(G)) if b[t]) for j in range(len(G))] for b in B]
    return [[sum(BG[i][t] * B[j][t] for t in range(len(G)) if B[j][t]) for j in range(len(B))] for i in range(len(B))]

def matmul(A, B):
    return [[sum(a[t] * B[t][j] for t in range(len(B)) if a[t]) for j in range(len(B[0]))] for a in A]

def lll_rows(B, G, delta=0.99, rounds=40):
    """Float-guided LLL: returns U B with U unimodular (exact integer row operations on B)."""
    k = len(B)
    if k <= 1: return [list(b) for b in B]
    B = [list(b) for b in B]
    for _ in range(rounds):
        Gb = np.array(gram(B, G), dtype=np.float64)
        try: L = np.linalg.cholesky(Gb)
        except np.linalg.LinAlgError:
            B = lll_integral(B, G); continue
        b = L.copy()                                   # rows = the basis in an orthonormal frame
        U = np.array([[1 if i == j else 0 for j in range(k)] for i in range(k)], dtype=object)
        bs = np.zeros_like(b); Bn = np.zeros(k); mu = np.zeros((k, k))
        bs[0] = b[0]; Bn[0] = b[0] @ b[0]
        kk, changed, steps = 1, False, 0
        while kk < k:
            steps += 1
            if steps > 200000: break
            if DEADLINE is not None and not (steps & 255) and _time.time() > DEADLINE: raise Timeout()
            co = (bs[:kk] @ b[kk]) / Bn[:kk]
            for j in range(kk - 1, -1, -1):
                q = int(round(co[j])) if abs(co[j]) > 0.51 else 0
                if q:
                    b[kk] -= q * b[j]; U[kk] = U[kk] - q * U[j]; changed = True
                    co[:j] -= q * mu[j, :j]; co[j] -= q
            mu[kk, :kk] = co
            bs[kk] = b[kk] - co @ bs[:kk]; Bn[kk] = bs[kk] @ bs[kk]
            if Bn[kk] >= (delta - co[kk - 1] ** 2) * Bn[kk - 1]:
                kk += 1
            else:
                b[[kk - 1, kk]] = b[[kk, kk - 1]]; U[[kk - 1, kk]] = U[[kk, kk - 1]]; changed = True
                if kk == 1: bs[0] = b[0]; Bn[0] = b[0] @ b[0]
                else: kk -= 1
        if not changed: break
        B = matmul([[int(x) for x in row] for row in U], B)
    return B

def lll_integral(B, G, num=3, den=4):
    """Exact integral LLL (Cohen, Alg. 2.6.7) on rows B with Gram G: used when the float guide is ill conditioned.
    Only unimodular row operations are applied to B, so the result is a basis of the same lattice whatever happens."""
    B = [list(b) for b in B]; k = len(B)
    if k <= 1: return B
    Gb = gram(B, G)                                    # kept up to date with the row operations
    d = [1] + [0] * k; lam = [[0] * k for _ in range(k)]
    d[1] = Gb[0][0]
    def addrow(i, j, q):                               # b_i -= q b_j
        B[i] = [x - q * y for x, y in zip(B[i], B[j])]
        gi, gj = Gb[i], Gb[j]
        gii = gi[i] - 2 * q * gi[j] + q * q * gj[j]
        for t in range(k):
            if t != i:
                val = gi[t] - q * gj[t]; gi[t] = val; Gb[t][i] = val
        gi[i] = gii
    def swaprows(i, j):
        B[i], B[j] = B[j], B[i]; Gb[i], Gb[j] = Gb[j], Gb[i]
        for t in range(k): Gb[t][i], Gb[t][j] = Gb[t][j], Gb[t][i]
    def red(kk, l):
        if 2 * abs(lam[kk][l]) > d[l + 1]:
            q = (2 * lam[kk][l] + d[l + 1]) // (2 * d[l + 1])
            addrow(kk, l, q)
            lam[kk][l] -= q * d[l + 1]
            for i in range(l): lam[kk][i] -= q * lam[l][i]
    kk, kmax, steps = 1, 0, 0
    while kk < k:
        steps += 1
        if DEADLINE is not None and not (steps & 63) and _time.time() > DEADLINE: raise Timeout()
        if steps > 400000: break
        if kk > kmax:
            kmax = kk
            for j in range(kk + 1):
                u = Gb[kk][j]
                for i in range(j): u = (d[i + 1] * u - lam[kk][i] * lam[j][i]) // d[i]
                if j < kk: lam[kk][j] = u
                else: d[kk + 1] = u
        red(kk, kk - 1)
        if den * d[kk + 1] * d[kk - 1] < num * d[kk] * d[kk] - den * lam[kk][kk - 1] ** 2:
            swaprows(kk, kk - 1)
            for j in range(kk - 1): lam[kk][j], lam[kk - 1][j] = lam[kk - 1][j], lam[kk][j]
            la = lam[kk][kk - 1]
            Bq = (d[kk - 1] * d[kk + 1] + la * la) // d[kk]
            for i in range(kk + 1, kmax + 1):
                t = lam[i][kk]
                lam[i][kk] = (d[kk + 1] * lam[i][kk - 1] - la * t) // d[kk]
                lam[i][kk - 1] = (Bq * t + la * lam[i][kk]) // d[kk + 1]
            d[kk] = Bq
            kk = max(1, kk - 1)
        else:
            for l in range(kk - 2, -1, -1): red(kk, l)
            kk += 1
    return B

def ldl_int(Gb):
    """Integral Gram-Schmidt: D[0..k] (leading minors, D[0] = 1) and lam[i][j] (i > j) with mu_ij = lam[i][j] / D[j+1]."""
    k = len(Gb)
    D = [1] + [0] * k
    lam = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1):
            u = Gb[i][j]
            for t in range(j):
                u, rem = divmod(D[t + 1] * u - lam[i][t] * lam[j][t], D[t])
                assert rem == 0
            if j < i: lam[i][j] = u
            else:
                assert u > 0, 'Gram matrix not positive definite'
                D[i + 1] = u
    return D, lam

def enum_exact(Gb, bound, cap=None):
    """All nonzero x in Z^k with x Gb x^T <= bound, as (x, value). Exact integer arithmetic.
    Q(x) = sum_j N_j^2 / (D_j D_{j+1}),  N_j = x_j D_{j+1} + sum_{i > j} x_i lam[i][j].
    Raises Cap after `cap` nodes. Returns (list, nodes)."""
    k = len(Gb)
    D, lam = ldl_int(Gb)
    out, x = [], [0] * k
    nodes = 0
    shorter = [0]
    def rec(j, rem):
        nonlocal nodes
        nodes += 1
        if cap is not None and nodes > cap: raise Cap()
        if DEADLINE is not None and not (nodes & 1023) and _time.time() > DEADLINE: raise Timeout()
        if j < 0:
            if rem == 0: out.append((tuple(x), bound))            # only the vectors of norm exactly `bound` are kept
            elif any(x): shorter[0] += 1                          # (memory); the shorter ones are counted
            return
        den = D[j] * D[j + 1]
        S = 0
        for i in range(j + 1, k):
            if x[i]: S += x[i] * lam[i][j]
        Rr = isqrt((rem.numerator * den) // rem.denominator)          # |N_j| <= floor(sqrt(rem * den))
        D1 = D[j + 1]
        lo = -((Rr + S) // D1); hi = (Rr - S) // D1
        for xj in range(lo, hi + 1):
            x[j] = xj
            Nj = xj * D1 + S
            rec(j - 1, rem - Fraction(Nj * Nj, den))
        x[j] = 0
    rec(k - 1, Fraction(bound))
    return out, nodes, shorter[0]

# ----------------------------------------------------------------------------- primes above q, by valuations
class PrimesAbove:
    """The primes of Z[zeta_M] above q. M = q^b M1. P_i <-> irreducible factor f_i of Phi_M1 mod q.
    v_{P_i}(x) >= a  <=>  for every digit k < E: v_{p_i}(c_k) >= ceil((a - k)/E), where x = sum_k c_k pi^k,
    pi = 1 - zeta_{q^b}, c_k in Z[zeta_M1] (E = phi(q^b); pi is an Eisenstein uniformiser over the unramified part)."""
    def __init__(self, M, q):
        self.M, self.q = M, q
        b, M1 = 0, M
        while M1 % q == 0: M1 //= q; b += 1
        Q = q ** b
        self.b, self.M1, self.Q = b, M1, Q
        self.E = euler_phi(Q)
        R, R1 = Ring.get(M), Ring.get(M1)
        self.R, self.R1 = R, R1
        d, d1, E = R.d, R1.d, self.E
        assert d == d1 * E
        # digits: x (power basis of zeta_M) -> c[k][.] in Z[zeta_M1], zeta_M = zeta_M1^u * zeta_Q^w
        if b == 0:
            self.dig = [[[1 if j == i else 0 for j in range(d)] for i in range(d)]]       # dig[k][i] = c_k of zeta^i
        else:
            RQ = Ring.get(Q)
            u = pow(Q, -1, M1) if M1 > 1 else 0
            w = pow(M1, -1, Q)
            assert (Q * u + M1 * w) % M == 1 % M
            # zeta_Q^l = (1 - pi)^l = sum_m C(l, m) (-1)^m pi^m, l < E
            topi = [[math.comb(l, m) * (-1) ** m for m in range(E)] for l in range(E)]
            self.dig = [[None] * d for _ in range(E)]
            for i in range(d):
                zq = RQ.pw[w * i % Q]                                                    # in powers of zeta_Q
                pic = [sum(zq[l] * topi[l][m] for l in range(E)) for m in range(E)]     # in powers of pi
                z1 = R1.pw[u * i % M1]
                for kk in range(E): self.dig[kk][i] = [pic[kk] * z for z in z1]
        self.facs = factor_cyclo_mod(M1, q)
        self.g = len(self.facs); self.f = len(self.facs[0]) - 1
        assert self.g * self.f == d1
        self._red = {}
        self._cols = {}
        self._colmods = {}
    def perm(self, t):
        """sigma_t(P_i) = P_perm[i]: sigma_t(f_i(zeta_M1)) = f_i(zeta_M1^t) lies in exactly one prime."""
        q, M1 = self.q, self.M1
        Phi = [c % q for c in cyclo(M1)]
        xt = pm_divmod([0] * (t % M1) + [1], Phi, q)[1] if M1 > 1 else [1]
        out = []
        for F in self.facs:
            acc = []
            for c in reversed(F):                                  # Horner: F(x^t) mod Phi
                acc = pm_divmod(pm_mul(acc, xt, q), Phi, q)[1]
                acc = pm_sub(acc, [(-c) % q], q)
            hits = [j for j, Fj in enumerate(self.facs) if not pm_divmod(acc, Fj, q)[1]]
            assert len(hits) == 1
            out.append(hits[0])
        assert sorted(out) == list(range(self.g))
        return out
    def red(self, i, m):
        """(d1, f) matrix mod q^m: row j = x^j mod (F_i lifted to q^m)."""
        key = (i, m)
        if key not in self._red:
            q, mod = self.q, self.q ** m
            F = hensel_lift(list(cyclo(self.M1)), self.facs[i], q, m)
            f = self.f
            rows, cur = [], [1] + [0] * (f - 1)
            for _ in range(self.R1.d):
                rows.append(cur[:])
                top = cur[-1]; cur = [0] + cur[:-1]
                if top: cur = [(c - top * F[j]) % mod for j, c in enumerate(cur)]
            self._red[key] = rows
        return self._red[key]
    def cols(self, i, a, N):
        """Columns (length d, mod N) whose vanishing mod N on x says v_{P_i}(x) >= a."""
        key = (i, a, N)
        if key not in self._cols:
            q, E, d = self.q, self.E, self.R.d
            out, mods = [], []
            for kk in range(E):
                m = -((kk - a) // E)                               # ceil((a - kk) / E)
                if m <= 0: continue
                mod = q ** m
                assert N % mod == 0
                red = self.red(i, m)
                sc = N // mod
                for c in range(self.f):
                    col = [(sum(self.dig[kk][x][j] * red[j][c] for j in range(self.R1.d)) % mod) * sc for x in range(d)]
                    out.append(col)
                    mods.append(mod)
            self._cols[key] = out
            self._colmods[key] = mods
        return self._cols[key]
    def col_mods(self, i, a, N):
        self.cols(i, a, N)
        return self._colmods[(i, a, N)]

_PA = {}
def primes_above(M, q):
    if (M, q) not in _PA: _PA[(M, q)] = PrimesAbove(M, q)
    return _PA[(M, q)]

# ----------------------------------------------------------------------------- the solver
class Stats(dict):
    def bump(self, key, by=1): self[key] = self.get(key, 0) + by

def solve_in_lattice(M, n, BL, st, use_primes=True, close_cap=3000, final_cap=None, order='strong', force=None):
    """All alpha in the Z-span of BL (rows, power-basis vectors of Z[zeta_M]) with alpha conj(alpha) = n.
    Tree over the conjugate pairs of primes above n; a node is closed once every vector of trace norm <= phi(M) n
    of its lattice has been listed exactly (every solution has one exponent vector, so nothing is lost)."""
    R = Ring.get(M)
    k = len(BL)
    st['rank'] = max(st.get('rank', 0), k)
    if k == 0: return set()
    target = R.d * n
    BL = lll_rows(BL, R.G)
    GL = gram(BL, R.G)
    N = n
    fixed, pairs = [], []
    if use_primes:
        for q in prime_factors(n):
            P = primes_above(M, q)
            tot = valuation(n, q) * P.E
            cj = P.perm(M - 1 if M > 1 else 1)
            seen = set()
            for i in range(P.g):
                if i in seen: continue
                j = cj[i]; seen.update((i, j))
                if i == j:
                    if tot % 2: st['mann'] = True; return set()
                    fixed.append((P, i, tot // 2))
                else:
                    pairs.append((P, i, j, tot))
        if order == 'strong': pairs.sort(key=lambda t: -(t[0].q ** t[0].f))
        elif order == 'weak': pairs.sort(key=lambda t: (t[0].q ** t[0].f))
    sols = set()
    ident = [[1 if j == i else 0 for j in range(k)] for i in range(k)]
    BATCH = 10 ** 6            # index added per reduction step (keeps the float guide of the LLL well conditioned)
    def refine(T, new):
        """Reduced basis (rows, in BL coordinates) of {y in span(T) : the new constraints}; T reduced."""
        cols, mods = [], []
        for (P, i, a) in new:
            if a > 0:
                for col, md in zip(P.cols(i, a, N), P.col_mods(i, a, N)):
                    cols.append([sum(BL[r][x] * col[x] for x in range(R.d) if BL[r][x]) % N for r in range(k)])
                    mods.append(md)
        pos = 0
        while pos < len(cols):
            end, idx = pos, 1
            while end < len(cols) and (end == pos or idx * mods[end] <= BATCH): idx *= mods[end]; end += 1
            sub = [[sum(t[r] * c[r] for r in range(k) if t[r]) % N for t in T] for c in cols[pos:end]]   # in T coordinates
            T = lll_rows(matmul(congruence_lattice(k, sub, N), T), GL)
            pos = end
        return T
    def node(new, T, depth):
        if DEADLINE is not None and _time.time() > DEADLINE: raise Timeout()
        T = refine(T, new)
        Gb = gram(T, GL)
        last = depth == len(pairs)
        st.bump('lattices')
        try:
            vecs, nodes, nshort = enum_exact(Gb, target, final_cap if last else close_cap)
        except Cap:
            st.bump('fp_nodes', (final_cap if last else close_cap))
            if last: raise
            P, i, j, tot = pairs[depth]
            for a in range(tot + 1):
                node([(P, i, a), (P, j, tot - a)], T, depth + 1)
            return
        st.bump('fp_nodes', nodes)
        if nshort and last and use_primes: st.bump('shorter_in_full_ideal', nshort)   # would contradict AM-GM: stays 0
        for y, val in vecs:
            z = [sum(y[r] * T[r][c] for r in range(k)) for c in range(k)]
            al = [sum(z[r] * BL[r][x] for r in range(k)) for x in range(R.d)]
            if R.is_norm(al, n): sols.add(tuple(al))
    if force is not None:
        # one ideal only: force = {(q, i): a} for every prime; all its constraints at once, then the full enumeration
        cons = [(primes_above(M, q), i, a) for (q, i), a in sorted(force.items())]
        node(cons, ident, len(pairs))
        return sols
    node(fixed, ident, 0)
    return sols

def stabiliser(M, n):
    """All t in (Z/M)^* with sigma_t(P) = P for every prime P above n (computed prime by prime, no formula)."""
    H = []
    PA = [primes_above(M, q) for q in prime_factors(n)]
    cache = {}
    for t in units(M):
        if DEADLINE is not None and _time.time() > DEADLINE: raise Timeout()
        ok = True
        for P in PA:
            key = (P.q, t % P.M1)
            if key not in cache: cache[key] = P.perm(t % P.M1 if P.M1 > 1 else 1) == list(range(P.g))
            if not cache[key]: ok = False; break
        if ok: H.append(t)
    return H

def generators(H, M, maxgens=3):
    """A short generating list for a subgroup H of (Z/M)^* (greedy by order); stops after maxgens (a subgroup)."""
    gens, span = [], {1 % M}
    while len(span) < len(H) and len(gens) < maxgens:
        best = max((t for t in H if t not in span), key=lambda t: (len({(s * pow(t, e, M)) % M for s in span for e in range(mult_order(t, M))}), -t))
        gens.append(best)
        span = {(s * pow(best, e, M)) % M for s in span for e in range(mult_order(best, M))}
    return gens, span

def full_list(M, n, st=None, descent=True, use_primes=True, close_cap=3000, final_cap=None, order='strong', maxgens=2, lattices_only=False):
    """Every alpha in Z[zeta_M] with alpha conj(alpha) = n, as a sorted list of power-basis tuples."""
    st = Stats() if st is None else st
    R = Ring.get(M); d = R.d
    roots = R.roots_of_unity()
    H = stabiliser(M, n) if descent else [1 % M if M > 1 else 1]
    gens, span = generators(H, M, maxgens)
    gens = [t for t in gens if t % M != 1 % M]
    st['H'] = len(H); st['gens'] = gens; st['Hused'] = len(span)
    if not gens:
        if lattices_only: return [[[1 if j == i else 0 for j in range(d)] for i in range(d)]]
        base = solve_in_lattice(M, n, [[1 if j == i else 0 for j in range(d)] for i in range(d)], st, use_primes, close_cap, final_cap, order)
        st['twists'] = 1
        return sorted(base)
    nr = len(roots)                                      # root[a] = g^a; products and sigma_t by index arithmetic,
    def rmul(a, b): return (a + b) % nr                  # checked on the generator against the ring itself
    def tact(t): return t if (M % 2 == 0 or t % 2 == 1) else t + M
    def rsig(a, t): return a * tact(t) % nr
    one = 0
    assert roots[0] == R.pw[0] and all(tuple(R.mul(list(roots[a]), list(roots[1]))) == roots[(a + 1) % nr] for a in range(nr))
    for t in gens: assert tuple(R.sigma(list(roots[1]), t)) == roots[rsig(1, t)]
    inv = {a: (-a) % nr for a in range(nr)}
    # twists eps = (eps_1..eps_r): sigma_{t_i}(alpha) = eps_i alpha. Necessary: prod_{l < ord t_i} sigma_{t_i}^l(eps_i) = 1.
    cand = []
    for t in gens:
        o = mult_order(t, M); ok = []
        for e in range(nr):
            p, cur = one, e
            for _ in range(o): p = rmul(p, cur); cur = rsig(cur, t)
            if p == one: ok.append(e)
        cand.append(ok)
    cob = sorted({tuple(rmul(rsig(eta, t), inv[eta]) for t in gens) for eta in range(nr)})
    seen, reps = set(), []
    for eps in itertools.product(*cand):
        if eps in seen: continue
        # sigma_s sigma_t = sigma_t sigma_s on alpha: sigma_s(eps_t) eps_s = sigma_t(eps_s) eps_t, else the lattice is 0
        if any(rmul(rsig(eps[b], gens[a]), eps[a]) != rmul(rsig(eps[a], gens[b]), eps[b]) for a in range(len(gens)) for b in range(a)):
            continue
        reps.append(eps)
        for cb in cob: seen.add(tuple(rmul(e, c) for e, c in zip(eps, cb)))
    st['twists'] = len(reps)
    sols = [] if lattices_only else set()
    for eps in reps:
        BL = [[1 if j == i else 0 for j in range(d)] for i in range(d)]
        for e, t in zip(eps, gens):                      # one generator after the other, inside the kernel so far
            S = R.sigma_matrix(t); Mg = R.mul_matrix(list(roots[e]))
            Dm = [[S[i][j] - Mg[i][j] for j in range(d)] for i in range(d)]
            K = left_kernel(matmul(BL, Dm))
            if not K: BL = []; break
            BL = echelon_rows(matmul(K, BL))
        if not BL: continue
        st.bump('lattices_twist')
        if lattices_only: sols.append(BL); continue
        sols |= solve_in_lattice(M, n, BL, st, use_primes, close_cap, final_cap, order)
    if lattices_only: return sols
    out = set()
    if sols:
        base = np.array(sorted(sols), dtype=np.int64)
        for a in range(nr): out.update(map(tuple, (base @ R.root_matrix(a)).tolist()))
    return sorted(out)

# ----------------------------------------------------------------------------- ideals by definition (validation only)
def ideal_hnf(rows, d):
    """Triangular Z-basis of the lattice spanned by integer rows (full rank d expected)."""
    pool = [list(r) for r in rows if any(r)]
    T = []
    for c in range(d):
        piv = None; rest = []
        for w in pool:
            if w[c] == 0: rest.append(w); continue
            if piv is None: piv = w; continue
            g, s, t = xgcd(piv[c], w[c])
            ag, bg = piv[c] // g, w[c] // g
            piv, w2 = [s * x + t * y for x, y in zip(piv, w)], [ag * y - bg * x for x, y in zip(piv, w)]
            if any(w2): rest.append(w2)
        assert piv is not None
        if piv[c] < 0: piv = [-x for x in piv]
        T.append(piv); pool = rest
    for c in range(d):                                  # reduce above the diagonal (ascending): canonical form
        for r in range(c):
            f = T[r][c] // T[c][c]
            if f: T[r] = [x - f * y for x, y in zip(T[r], T[c])]
    return T

def tri_mod(pool, k, N):
    """Upper triangular Z-basis of span(pool) + N Z^k (rows of pool are length-k integer vectors)."""
    pool = [[x % N for x in w] for w in pool]
    pool = [w for w in pool if any(w)]
    T = []
    for c in range(k):
        rows = [w for w in pool if w[c]]
        rest = [w for w in pool if not w[c]]
        p = [0] * k; p[c] = N
        for w in rows:
            g, s_, t_ = xgcd(p[c], w[c])
            ag, bg = p[c] // g, w[c] // g
            p, w2 = [s_ * x + t_ * y for x, y in zip(p, w)], [ag * y - bg * x for x, y in zip(p, w)]
            w2 = [x % N for x in w2]
            if any(w2): rest.append(w2)
            p = [p[j] if j <= c else p[j] % N for j in range(k)]
        T.append(p); pool = rest
    assert not pool
    return T

def ideal_mul(R, A, gens, N=None):
    """HNF of the ideal A * (gens) (A a Z-basis, gens elements). N: a known integer inside the product (the rows are
    reduced mod N and N Z^d is added, which changes nothing and keeps the numbers small)."""
    rows = []
    for g in gens:
        for a in A: rows.append(R.mul(a, g))
    if N is not None: rows = tri_mod(rows, R.d, N)
    return ideal_hnf(rows, R.d)

def prime_gens(M, q, i):
    """Generators (q, pi, f_i(zeta_M1)) of P_i, as elements of Z[zeta_M]."""
    P = primes_above(M, q); R = P.R; d = R.d
    gens = [[q] + [0] * (d - 1)]
    if P.b:
        e = [0] * d
        for x, y in zip(range(d), R.pw[0]): e[x] += y
        z = R.pw[(M // P.Q) % M]                           # zeta_Q = zeta_M^(M / Q)
        gens.append([e[x] - z[x] for x in range(d)])
    f = [0] * d
    for kx, c in enumerate(P.facs[i]):
        z = R.pw[(kx * (M // P.M1)) % M]                   # zeta_M1 = zeta_M^(M / M1)
        for x in range(d): f[x] += c * z[x]
    gens.append(f)
    return gens
