# Spectral lists: every X in Z[zeta_u][V] (orbit-constant, fibre values) with X X^(-1) = n (+ mu V), found from its
# character values. Each value alpha = psi(X) lies in the lattice Lam = psi(orbit module) inside Z[zeta_M],
# M = u * ord(psi), and alpha conj(alpha) = n. So (alpha) = a with a conj(a) = (n): a runs over the exponent vectors on
# the primes above n; alpha is a vector of a cap Lam of trace norm phi(M) n, the AM-GM minimum of that lattice.
# Per ideal: congruence lattice -> LLL -> Fincke-Pohst at the minimum. Then Fourier inversion on V with integrality.
# Exploration code: floating-point LLL/FP with slack, every solution re-checked exactly. Not a certificate.
import sys, os, math, itertools, time, subprocess
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import join as J
LATMIN = os.path.join(HERE, 'latmin3.exe') if os.path.exists(os.path.join(HERE, 'latmin3.exe')) else os.path.join(HERE, 'latmin.exe')
from join import phi, prime_factors, cyclotomic, redmat, ramanujan, mult_order, generated, orbits_of_maps, Cut

DMAX = 44               # largest lattice rank attempted
IDEAL_CAP = 60000       # largest number of ideals per character class
FP_NODES = 5_000_000     # Fincke-Pohst node cap per lattice
STATS = {}
ADAPT_FROM = int(os.environ.get('SPEC_ADAPT_FROM', '3000'))         # more ideals than this: adaptive branch-and-close instead of one lattice per ideal
ADAPT_BATCH = 64          # nodes per latmin call in the adaptive search
ADAPT_CAP = 20000         # Fincke-Pohst nodes allowed when trying to close an inner node
ADAPT_LATTICES = 200000   # lattices allowed in one adaptive search
FORCE_FULL = False        # experiment: channel lists without any multiplier (every solution, as in mode C)
SKIP_RAMIFIED = False     # experiment: ignore the primes of n that divide M (larger enumerations, no ramified theory)
SKIP_ALL_PRIMES = False   # experiment: no ideal information at all (descent lattice, every vector of trace norm phi(M) n)
NO_DESCENT = False        # experiment: no twisted-invariant lattices (full rank phi(M))

# ------------------------------------------------------------------ polynomials mod a prime q (low degree first)
def ptrim(a):
    while a and a[-1] == 0: a.pop()
    return a
def pdivmod(a, b, q):
    a = a[:]; out = [0] * max(0, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, q)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1] * inv % q
        out[i] = c
        if c:
            for j, bj in enumerate(b): a[i + j] = (a[i + j] - c * bj) % q
    return ptrim(out), ptrim(a[:len(b) - 1])
def pgcd(a, b, q):
    a, b = ptrim(a[:]), ptrim(b[:])
    while b:
        a, b = b, pdivmod(a, b, q)[1]
    if a:
        inv = pow(a[-1], -1, q); a = [c * inv % q for c in a]
    return a

def factor_cyclotomic(m, q):
    """Irreducible factors of Phi_m mod q (q prime, q does not divide m), monic, as lists."""
    Phi = [c % q for c in cyclotomic(m)]
    if m == 1: return [Phi]
    f = mult_order(q, m)
    facs = [Phi]
    seen = set()
    for j0 in range(1, m):
        if j0 in seen: continue
        orb, j = [], j0
        while j not in seen: seen.add(j); orb.append(j); j = j * q % m
        h = [0] * m
        for j in orb: h[j] = 1
        h = pdivmod(ptrim(h), Phi, q)[1]
        new = []
        for F in facs:
            if len(F) - 1 == f: new.append(F); continue
            rest = F
            for s in range(q):
                if len(rest) - 1 == f: break
                hs = h[:] if h else [0]
                hs[0] = (hs[0] - s) % q
                g = pgcd(rest, ptrim(hs[:]), q)
                if 1 < len(g) < len(rest):
                    new.append(g); rest = pdivmod(rest, g, q)[0]
                    inv = pow(rest[-1], -1, q); rest = [c * inv % q for c in rest]
            new.append(rest)
        facs = new
        if all(len(F) - 1 == f for F in facs): break
    assert all(len(F) - 1 == f for F in facs) and len(facs) * f == len(Phi) - 1, (m, q)
    return facs

def reciprocal(F, q):
    r = F[::-1]; inv = pow(r[-1], -1, q)
    return [c * inv % q for c in r]

# ------------------------------------------------------------------ Z[zeta_M]
class Cyc:
    cache = {}
    def __init__(self, M):
        self.M, self.d = M, phi(M)
        self.red = redmat(M).astype(object)           # (M, d)
        self.G = np.array([[ramanujan(M, i - j) for j in range(self.d)] for i in range(self.d)], dtype=np.int64)
    @staticmethod
    def get(M):
        if M not in Cyc.cache: Cyc.cache[M] = Cyc(M)
        return Cyc.cache[M]
    def from_exp(self, e):
        """Vector of length M (coefficients of zeta^j) -> reduced."""
        return np.array(e, dtype=object) @ self.red
    def mul(self, a, b, mod=None):
        c = np.convolve(np.array(a, dtype=object), np.array(b, dtype=object))
        e = np.zeros(self.M, dtype=object)
        for i, x in enumerate(c): e[i % self.M] += x
        r = e @ self.red
        return r % mod if mod else r
    def mul64(self, a, b, mod):
        if not hasattr(self, 'red64m'): self.red64m = self.red.astype(np.int64)
        c = np.convolve(np.array(a, dtype=np.int64) % mod, np.array(b, dtype=np.int64) % mod) % mod
        e = np.zeros(self.M, dtype=np.int64)
        np.add.at(e, np.arange(len(c)) % self.M, c)
        return ((e % mod) @ (self.red64m % mod)) % mod
    def mulmat(self, g, mod=None):
        """(d, d): row i = zeta^i * g."""
        rows = []
        for i in range(self.d):
            z = np.zeros(self.d, dtype=object); z[i] = 1
            rows.append(self.mul(z, g, mod))
        return np.array(rows, dtype=object)
    def conj(self, a):
        e = np.zeros(self.M, dtype=object)
        for i, x in enumerate(a): e[(-i) % self.M] += x
        return e @ self.red
    def one(self):
        z = np.zeros(self.d, dtype=object); z[0] = 1; return z
    def is_norm(self, al, n):
        """alpha conj(alpha) == n, for a small integer vector alpha (exact in int64 when |entries| < 2^20)."""
        a = np.array(al, dtype=np.int64)
        if np.abs(a).max() >= 1 << 20:
            pr = self.mul(al, self.conj(al)); return pr[0] == n and not any(pr[1:])
        if not hasattr(self, 'red64'):
            self.red64 = self.red.astype(np.int64)
            self.conj64 = np.array([list(self.conj(r)) for r in np.eye(self.d, dtype=object)], dtype=np.int64)
        b = a @ self.conj64
        c = np.convolve(a, b)
        e = np.zeros(self.M, dtype=np.int64)
        np.add.at(e, np.arange(len(c)) % self.M, c)
        r = e @ self.red64
        return r[0] == n and not r[1:].any()
    def power(self, g, k, mod):
        r = np.array(self.one(), dtype=np.int64)
        g = np.array([int(t) % mod for t in g], dtype=np.int64)
        for _ in range(k): r = self.mul64(r, g, mod)
        return r

def primes_above(M, q):
    """Primes of Q(zeta_M) above q: dict with E (ramification index), pi (reduced vector), C (list of complement
    elements, reduced), conj (index of the conjugate prime)."""
    b, Mp = 0, M
    while Mp % q == 0: Mp //= q; b += 1
    R = Cyc.get(M)
    E = phi(q ** b)
    pi = R.one()
    if b:
        e = [0] * M; e[0] += 1; e[(M // q ** b) % M] -= 1
        pi = R.from_exp(e)
    facs = factor_cyclotomic(Mp, q)
    Phi = [c % q for c in cyclotomic(Mp)]
    C = []
    for F in facs:
        co = pdivmod(Phi, F, q)[0]
        e = [0] * M
        for kx, c in enumerate(co): e[(kx * (M // Mp)) % M] += c
        C.append(R.from_exp(e))
    key = [tuple(F) for F in facs]
    cj = [key.index(tuple(reciprocal(F, q))) for F in facs]
    P = dict(q=q, E=E, pi=pi, C=C, conj=cj, g=len(facs), facs=facs, Mp=Mp)
    if len(facs) > 1:
        F0 = facs[0]
        sub = generated(q % Mp, Mp)
        reps, seen = [], set()
        for c in range(1, Mp):
            if math.gcd(c, Mp) != 1 or c in seen: continue
            reps.append(c); seen |= {c * t % Mp for t in sub}
        label = {}
        for c in reps:                                   # rho = x mod F0; which factor has the root rho^c ?
            rc = ppowmod([0, 1], c, F0, q)
            for i, Fi in enumerate(facs):
                if i in label: continue
                acc = []
                for co in reversed(Fi):
                    acc = pdivmod(pmul(acc, rc, q), F0, q)[1]
                    if acc: acc[0] = (acc[0] + co) % q
                    else: acc = [co % q]
                    acc = ptrim(acc)
                if not acc: label[i] = c; break
        assert len(label) == len(facs)
        P['label'] = label
        P['coset_of'] = {}
        for i, c in label.items():
            for t in sub: P['coset_of'][c * t % Mp] = i
    return P

# ------------------------------------------------------------------ lattices
def xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        qq = a // b
        a, b = b, a - qq * b
        x0, x1 = x1, x0 - qq * x1
        y0, y1 = y1, y0 - qq * y1
    return a, x0, y0

def hnf_mod(rows, N):
    """Upper triangular T (d, d): rows of T and N Z^d generate rowspan(rows) + N Z^d; T[c, c] divides N."""
    pool = np.array(rows, dtype=np.int64) % N
    d = pool.shape[1]
    T = np.zeros((d, d), dtype=np.int64)
    for c in range(d):
        idx = np.nonzero(pool[:, c])[0]
        if len(idx) == 0:
            T[c, c] = N; continue
        p = int(idx[0])
        for i in idx[1:]:
            a, b = int(pool[p, c]), int(pool[i, c])
            if b % a == 0:
                pool[i] = (pool[i] - (b // a) * pool[p]) % N; continue
            g, s, t = xgcd(a, b)
            newp = (s * pool[p] + t * pool[i]) % N
            newi = ((a // g) * pool[i] - (b // g) * pool[p]) % N
            pool[p], pool[i] = newp, newi
        a = int(pool[p, c]); g = math.gcd(a, N)
        Ng = N // g
        s = pow(a // g, -1, Ng) if Ng > 1 else 1
        while math.gcd(s, N) != 1: s += Ng
        Rw = (s * pool[p]) % N
        T[c] = Rw
        pool[p] = (Ng * Rw) % N
    return T

def dual_basis(T, N):
    """Rows: a basis of {x in Z^d : T x = 0 mod N} (T upper triangular, N Z^d inside its row lattice)."""
    d = len(T)
    To = T.astype(object)
    Z = np.zeros((d, d), dtype=object)
    for i in range(d - 1, -1, -1):
        rhs = np.zeros(d, dtype=object); rhs[i] = N
        if i + 1 < d: rhs = rhs - To[i, i + 1:] @ Z[i + 1:]
        assert all(x % To[i, i] == 0 for x in rhs)
        Z[i] = rhs // To[i, i]
    for j in range(d):                       # columns are the basis; reduce above the diagonal
        for i in range(j - 1, -1, -1):
            qq = Z[i, j] // Z[i, i]
            if qq: Z[:, j] -= qq * Z[:, i]
    return Z.T.astype(np.int64)

def lll(W, Ch, delta=0.99, max_rounds=20000):
    """W (d, d) integer rows, Ch (d, m) float: Euclidean vectors are W @ Ch. Returns reduced W and R."""
    W = W.copy(); d = len(W)
    def qr(W):
        R = np.linalg.qr((W.astype(np.float64) @ Ch).T, mode='r')
        sg = np.sign(np.diag(R)); sg[sg == 0] = 1
        return R * sg[:, None]
    for _ in range(max_rounds):
        R = qr(W)
        for _it in range(4 * d):
            dg = np.diag(R)
            Tm = np.rint(np.triu(R / dg[:, None], 1))
            if not Tm.any(): break
            R = R - R @ Tm
            W = W - Tm.T.astype(np.int64) @ W
        dg = np.diag(R)
        if d < 2: return W, R
        sup = np.diag(R, 1)
        viol = np.nonzero(delta * dg[:-1] ** 2 > sup ** 2 + dg[1:] ** 2)[0]
        if len(viol) == 0:
            return W, qr(W)
        last = -2
        for kk in viol:
            if kk > last + 1:
                W[[kk, kk + 1]] = W[[kk + 1, kk]]; last = kk
    raise Cut('lll rounds')

def fincke_pohst(R, bound, cap):
    """All nonzero integer x with |sum x_j b_j|^2 <= bound; R upper triangular (columns = basis)."""
    d = R.shape[0]
    out, x, nodes = [], [0] * d, [0]
    Rl = R.tolist()
    diag = [Rl[i][i] for i in range(d)]
    def rec(i, rem):
        nodes[0] += 1
        if nodes[0] > cap: raise Cut('fp nodes')
        if i < 0:
            if any(x): out.append(tuple(x))
            return
        row = Rl[i]
        c = 0.0
        for j in range(i + 1, d):
            if x[j]: c += row[j] * x[j]
        c /= diag[i]
        r = math.sqrt(max(rem, 0.0)) / diag[i]
        for xi in range(math.ceil(-c - r), math.floor(-c + r) + 1):
            x[i] = xi
            y = (xi + c) * diag[i]
            rec(i - 1, rem - y * y)
        x[i] = 0
    rec(d - 1, bound * (1 + 1e-7) + 1e-5)
    return out

def int_rowspan(rows):
    """A Z-basis of the row span of an integer matrix (object ints)."""
    A = [list(map(int, r)) for r in rows]
    m = len(A[0]) if A else 0
    basis, r0 = [], 0
    for c in range(m):
        piv = None
        for i in range(r0, len(A)):
            if A[i][c] != 0:
                if piv is None: piv = i
                else:
                    a, b = A[piv][c], A[i][c]
                    g, s, t = xgcd(a, b)
                    rp = [s * x + t * y for x, y in zip(A[piv], A[i])]
                    ri = [(a // g) * y - (b // g) * x for x, y in zip(A[piv], A[i])]
                    A[piv], A[i] = rp, ri
        if piv is not None:
            A[r0], A[piv] = A[piv], A[r0]; r0 += 1
    return np.array(A[:r0], dtype=object)


def ppowmod(base, e, F, q):
    r, b = [1], base
    while e:
        if e & 1: r = pdivmod(pmul(r, b, q), F, q)[1]
        b = pdivmod(pmul(b, b, q), F, q)[1]; e >>= 1
    return r
def pmul(a, b, q):
    if not a or not b: return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): out[i + j] = (out[i + j] + x * y) % q
    return ptrim(out)

def prime_perm(P, s):
    """sigma_s (zeta -> zeta^s) on the primes above q: perm[i] = j with sigma_s(Q_i) = Q_j.
    alpha in Q_i iff alpha(rho^c_i) = 0; (sigma_s alpha)(rho^c) = alpha(rho^(c s)): so c_j = c_i / s."""
    if P['g'] == 1: return [0]
    Mp = P['Mp']; sinv = pow(s % Mp, -1, Mp)
    perm = [P['coset_of'][P['label'][i] * sinv % Mp] for i in range(P['g'])]
    assert sorted(perm) == list(range(P['g']))
    return perm

def lattice_stabiliser(M, Bas):
    """The s in (Z/M)^* with sigma_s(Lam) = Lam, and their matrices on reduced coordinates."""
    R = Cyc.get(M)
    B = np.array(Bas, dtype=np.float64)
    pin = np.linalg.pinv(B)
    Bo = np.array(Bas, dtype=object)
    out = {}
    for s in range(1, M + 1):
        if math.gcd(s, M) != 1: continue
        Sig = R.red[(np.arange(R.d) * s) % M]             # (d, d) object: row i = sigma_s(zeta^i)
        img = Bo @ Sig
        X = np.rint(np.array(img, dtype=np.float64) @ pin).astype(np.int64).astype(object)
        if (X @ Bo == img).all(): out[s] = Sig
    return out
# ------------------------------------------------------------------ solutions of alpha conj(alpha) = n in a lattice
def norm_solutions(M, n, Bas, deadline, st):
    """All alpha in the Z-span of Bas (rows, reduced vectors of Z[zeta_M]) with alpha conj(alpha) = n.
    Returns an int64 array (N, phi(M))."""
    R = Cyc.get(M)
    d = len(Bas)
    st['rank'] = max(st.get('rank', 0), d)
    if d == 0: return np.zeros((0, R.d), dtype=np.int64)
    if d > DMAX: raise Cut(f'rank {d}')
    G = np.array(Bas, dtype=object) @ R.G.astype(object) @ np.array(Bas, dtype=object).T
    Gf = np.array(G, dtype=np.float64)
    Ch0 = np.linalg.cholesky(Gf).T            # Gf = Ch0^T Ch0; vectors x @ Ch0^T ... use rows: x -> x @ L, L = cholesky lower
    Lw = np.linalg.cholesky(Gf)               # Gf = Lw Lw^T ; row vector x has Euclidean image x @ Lw
    # reduce the basis of Lam first
    W0, _ = lll(np.eye(d, dtype=np.int64), Lw)
    Bas = (W0.astype(object) @ np.array(Bas, dtype=object))
    G = Bas @ R.G.astype(object) @ Bas.T
    Lw = np.linalg.cholesky(np.array(G, dtype=np.float64))
    target = phi(M) * n
    # the primes and the admissible exponent vectors
    choices, blocks = [], {}
    N = 1
    for q in prime_factors(n):
        if SKIP_RAMIFIED and M % q == 0: continue
        if SKIP_ALL_PRIMES: continue
        e = 0
        while n % q ** (e + 1) == 0: e += 1
        P = primes_above(M, q)
        tot = e * P['E']
        per, done = [], set()
        for i in range(P['g']):
            if i in done: continue
            j = P['conj'][i]; done.update((i, j))
            if i == j:
                if tot % 2: return np.zeros((0, R.d), dtype=np.int64)      # Mann: no solution at all
                per.append([((i, tot // 2),)])
            else:
                per.append([((i, a), (j, tot - a)) for a in range(tot + 1)])
        cnt = math.prod(len(o) for o in per)
        qch = [sum(c, ()) for c in itertools.product(*per)] if cnt <= ADAPT_FROM else None
        choices.append((q, P, qch, per, cnt))
        Amax = -(-tot // P['E'])
        N *= q ** Amax
    nideals = math.prod(c[4] for c in choices)
    st['ideals'] = st.get('ideals', 0) + nideals
    def block(q, P, i, a):
        """HNF (mod q^A) of the congruences 'v_Q_i(alpha) >= a' in Lam-coordinates, and A."""
        key = (q, i, a)
        if key not in blocks:
            A = -(-a // P['E'])
            mod = q ** A
            g = R.power(P['C'][i], A, mod)
            g = R.mul64(g, R.power(P['pi'], P['E'] * A - a, mod), mod)
            Fm = np.array([R.mul64(np.array([int(t) % mod for t in br], dtype=np.int64), g, mod) for br in Bas], dtype=np.int64)   # (d, phi): column = functional
            blocks[key] = (hnf_mod(np.array(Fm.T, dtype=np.int64), mod), A)
        return blocks[key]
    sols = []
    if nideals > ADAPT_FROM:
        # adaptive: branch over the conjugate pairs of primes; close a node as soon as every vector of trace norm
        # phi(M) n of its lattice can be listed (a solution has exactly one exponent vector, so nothing is lost)
        pairs = [(q, P, opts) for (q, P, _, per, _) in choices for opts in per]
        pairs.sort(key=lambda t: len(t[2]))
        Gline = ' '.join(str(int(x)) for x in np.array(G, dtype=object).ravel())
        path = os.path.join(HERE, 'tmp', 'latad_%d.txt' % os.getpid())
        os.makedirs(os.path.dirname(path), exist_ok=True)
        def run_batch(Ws, cap):
            """latmin on a list of lattices: [(closed?, [alpha, ...])] in order."""
            with open(path, 'w') as f:
                f.write('%d %d %d %d' % (d, len(Ws), target, cap) + chr(10) + Gline + chr(10))
                for W in Ws: f.write(' '.join(map(str, W.ravel().tolist())) + chr(10))
            out = subprocess.run([LATMIN, path], capture_output=True, text=True).stdout.split(chr(10))
            res = []
            for line in out:
                if line.startswith('L'): res.append([line.split()[2] == 'ok', []])
                elif line.startswith('v'):
                    p = line.split()
                    if int(p[1]) == target: res[-1][1].append(np.array([int(t) for t in p[2:]], dtype=object) @ Bas)
            if len(res) != len(Ws): raise Cut('latmin failed')
            return res
        stack = [(0, [])]
        try:
            while stack:
                if time.time() > deadline: raise Cut('time')
                batch = [stack.pop() for _ in range(min(ADAPT_BATCH, len(stack)))]
                st['lattices'] = st.get('lattices', 0) + len(batch)
                if st['lattices'] > ADAPT_LATTICES: raise Cut('adaptive lattices')
                Ws = [dual_basis(hnf_mod(np.vstack(rows), N), N) if rows else np.eye(d, dtype=np.int64) for t, rows in batch]
                inner = [i for i, (t, rows) in enumerate(batch) if t < len(pairs)]
                last = [i for i, (t, rows) in enumerate(batch) if t == len(pairs)]
                results = {}
                if inner:
                    for i, r_ in zip(inner, run_batch([Ws[i] for i in inner], ADAPT_CAP)): results[i] = r_
                if last:
                    for i, r_ in zip(last, run_batch([Ws[i] for i in last], FP_NODES)): results[i] = r_
                for i, (t, rows) in enumerate(batch):
                    ok, vecs = results[i]
                    if ok:
                        for al in vecs:
                            if R.is_norm(al, n): sols.append(tuple(int(x) for x in al))
                        continue
                    if t == len(pairs): raise Cut('fp nodes')
                    q, P, opts = pairs[t]
                    for opt in opts:
                        new = []
                        for i2, a_ in opt:
                            if a_ == 0: continue
                            T_, A = block(q, P, i2, a_)
                            new.append((N // q ** A) * T_)
                        stack.append((t + 1, rows + new))
        finally:
            try: os.remove(path)
            except OSError: pass
        sols = sorted(set(sols))
        return np.array(sols, dtype=np.int64).reshape(len(sols), R.d)
    combos = list(itertools.product(*[c[2] for c in choices]))
    stab, perms = None, None
    if len(combos) > 24:
        stab = lattice_stabiliser(M, Bas)
        perms = {sx: [prime_perm(P, sx) for (q, P, _, _, _) in choices] for sx in stab}
    seen_combo = set()
    stab64 = {}
    pending = []
    Go = R.G.astype(object)
    def flush():
        if not pending: return
        if time.time() > deadline: raise Cut('time')
        path = os.path.join(HERE, 'tmp', 'latmin_%d.txt' % os.getpid())
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as f:
            f.write('%d %d %d %d\n' % (d, len(pending), target, FP_NODES))
            f.write(' '.join(str(int(x)) for x in np.array(G, dtype=object).ravel()) + '\n')
            for W, _ in pending: f.write(' '.join(map(str, W.ravel().tolist())) + '\n')
        out = subprocess.run([LATMIN, path], capture_output=True, text=True).stdout.split('\n')
        try: os.remove(path)
        except OSError: pass
        idx, nl = -1, 0
        for line in out:
            if line.startswith('L'):
                p = line.split(); idx = int(p[1]); nl += 1
                if len(p) > 4: st['fp_nodes'] = st.get('fp_nodes', 0) + int(p[4])
                if p[2] != 'ok': raise Cut('fp nodes')
            elif line.startswith('v'):
                p = line.split()
                if int(p[1]) != target: continue           # shorter vectors cannot be solutions (AM-GM); none expected
                al = np.array([int(t) for t in p[2:]], dtype=object) @ Bas
                if R.is_norm(al, n):
                    orbit_s = pending[idx][1]
                    if orbit_s is None: sols.append(tuple(int(t) for t in al))
                    else:
                        a64 = np.array(al, dtype=np.int64)
                        for sx in orbit_s.values():
                            if sx not in stab64: stab64[sx] = np.array(stab[sx], dtype=np.int64)
                            sols.append(tuple((a64 @ stab64[sx]).tolist()))
        if nl != len(pending): raise Cut('latmin failed')
        pending.clear()
    def act(combo, sx):
        res = []
        for vec, pm in zip(combo, perms[sx]):
            res.append(tuple(sorted((pm[i], a) for i, a in vec)))
        return tuple(res)
    def canon(combo): return tuple(tuple(sorted(vec)) for vec in combo)
    for combo in combos:
        if time.time() > deadline: raise Cut('time')
        orbit_s = None
        if stab is not None:
            cc = canon(combo)
            if cc in seen_combo: continue
            orbit_s = {}
            for sx in stab:
                im = act(cc, sx)
                if im not in orbit_s: orbit_s[im] = sx
            seen_combo.update(orbit_s)
        rows = []
        for (q, P, _, _, _), vec in zip(choices, combo):
            for i, a in vec:
                if a == 0: continue
                T, A = block(q, P, i, a)
                rows.append((N // q ** A) * T)
        if rows:
            T = hnf_mod(np.vstack(rows), N)
            W = dual_basis(T, N)
        else:
            W = np.eye(d, dtype=np.int64)
        pending.append((W, orbit_s))
        st['lattices'] = st.get('lattices', 0) + 1
        if len(pending) >= 128: flush()
    flush()
    sols = sorted(set(sols))
    return np.array(sols, dtype=np.int64).reshape(len(sols), R.d)

# ------------------------------------------------------------------ every alpha in Z[zeta_M] with alpha conj(alpha) = n
def left_null_mod_p(B, p):
    """A nonzero x mod p with x B = 0 mod p (B integer (d, m)), or None."""
    d, m = B.shape
    A = np.concatenate([np.array(B % p, dtype=np.int64), np.eye(d, dtype=np.int64)], axis=1)
    r0 = 0
    for c in range(m):
        piv = next((i for i in range(r0, d) if A[i, c] % p), None)
        if piv is None: continue
        A[[r0, piv]] = A[[piv, r0]]
        A[r0] = (A[r0] * pow(int(A[r0, c]), -1, p)) % p
        for i in range(d):
            if i != r0 and A[i, c]: A[i] = (A[i] - A[i, c] * A[r0]) % p
        r0 += 1
        if r0 == d: return None
    return A[r0, m:]

def saturate(B, primes):
    B = np.array(B, dtype=object)
    for p in primes:
        while True:
            x = left_null_mod_p(B, p)
            if x is None: break
            x = np.array([int(t) if int(t) <= p // 2 else int(t) - p for t in x], dtype=object)
            w = x @ B
            assert not any(int(t) % p for t in w)
            i = next(i for i in range(len(x)) if x[i])
            B[i] = w // p
    return B

def root_mult(M, a):
    """Matrix (phi, phi) of multiplication by zeta_mu^a, mu = M (M even) or 2M (M odd), on reduced coordinates."""
    R = Cyc.get(M)
    if M % 2 == 0: sh, sg = a % M, 1
    else: sh, sg = (a * (M + 1) // 2) % M, (-1) ** (a % 2)          # zeta_2M = -zeta_M^((M+1)/2)
    return sg * R.red[(np.arange(R.d) + sh) % M]

_FULL = {}
def full_solutions(M, n, deadline, st):
    """All alpha in Z[zeta_M] with alpha conj(alpha) = n. For t fixing every prime above n, sigma_t(alpha)/alpha is a
    root of unity (same ideal, all conjugates of modulus 1: Kronecker), so alpha = root of unity * element of a
    twisted-invariant lattice of rank phi(M)/ord(t). No multiplier theorem is used."""
    if (M, n) in _FULL: return _FULL[(M, n)]
    R = Cyc.get(M)
    Tp = set(t for t in range(1, M + 1) if math.gcd(t, M) == 1)
    for q in prime_factors(n):
        Mq = M
        while Mq % q == 0: Mq //= q
        gq = generated(q % Mq, Mq) if Mq > 1 else {0}
        Tp = {t for t in Tp if (t % Mq) in gq or Mq == 1}
    t, r = 1, 1
    for cand in sorted(Tp):
        o = mult_order(cand, M)
        if o > r: t, r = cand, o
    if NO_DESCENT: t, r = 1, 1
    st['full'] = dict(M=M, Tprime=len(Tp), r=r, rank=R.d // r)
    if R.d // r > DMAX: raise Cut(f'rank {R.d // r}')
    mu = M if M % 2 == 0 else 2 * M
    sols = set()
    if r == 1:
        S = norm_solutions(M, n, np.eye(R.d, dtype=object), deadline, st)
        sols = {tuple(int(x) for x in a) for a in S}
    else:
        tpow = [pow(t, i, mu * 0 + M) for i in range(r)]
        # sigma_t on zeta_mu: exponent multiplied by t' with t' = t mod M and t' odd (mod 2M)
        tm = t if (M % 2 == 0 or t % 2 == 1) else t + M
        geo = [sum(pow(tm, l, mu) for l in range(i)) % mu for i in range(r + 1)]      # 1 + t + ... + t^(i-1)
        js = [j for j in range(mu) if (j * geo[r]) % mu == 0]
        cob = {(a * (tm - 1)) % mu for a in range(mu)}
        reps, seen = [], set()
        for j in js:
            if j in seen: continue
            reps.append(j); seen |= {(j + c) % mu for c in cob}
        st['full']['cocycles'] = len(reps)
        Sig = [R.red[(np.arange(R.d) * pow(t, i, M)) % M] for i in range(r)]     # sigma_t^i on reduced coordinates
        Sig64 = [np.array(x, dtype=np.int64) for x in Sig]
        for j in reps:
            # twisted trace P(beta) = sum_i zeta^(-j geo_i) sigma^i(beta)
            P = sum(Sig64[i] @ np.array(root_mult(M, (-j * geo[i]) % mu), dtype=np.int64) for i in range(r)).astype(object)
            L0 = int_rowspan(P)
            if len(L0) == 0: continue
            Bas = saturate(L0, prime_factors(r))
            # check: sigma_t(b) = zeta^j b on the basis
            assert (Bas @ Sig[1] == Bas @ root_mult(M, j)).all()
            S = norm_solutions(M, n, Bas, deadline, st)
            for a in S: sols.add(tuple(int(x) for x in a))
        # all root-of-unity multiples
        base = np.array(sorted(sols), dtype=np.int64).reshape(len(sols), R.d)
        sols = set()
        if len(base):
            for a in range(mu):
                sols.update(map(tuple, (base @ np.array(root_mult(M, a), dtype=np.int64)).tolist()))
    out = np.array(sorted(sols), dtype=np.int64).reshape(len(sols), R.d)
    if len(_FULL) > 200: _FULL.clear()
    _FULL[(M, n)] = out
    return out

# ------------------------------------------------------------------ fibre values
_FC = {}
def fibre_supp(u, Mx, r, nU):
    """Minimal support of a fibre pattern (|c_j| <= Mx) with value r in Z[zeta_u] (reduced tuple), or -1."""
    key = (u, Mx, r)
    if key in _FC: return _FC[key]
    d = len(r)
    pf = prime_factors(u)
    if u == 1:
        res = abs(r[0]) if abs(r[0]) <= Mx else -1
    elif len(pf) == 1:
        step = u // pf[0]
        raw = list(r) + [0] * (u - d)
        res = 0
        for j in range(step):
            sl = raw[j::step]
            lo, hi = -Mx - min(sl), Mx - max(sl)
            if lo > hi: res = -1; break
            res += min(sum(abs(a + sh) for a in sl) for sh in range(lo, hi + 1))
    else:
        if not any(r): res = 0
        else:
            ra = np.array(r, dtype=np.float64)
            mx = max(abs(complex(ra @ np.exp(2j * np.pi * j * np.arange(d) / u))) for j in range(1, u) if math.gcd(j, u) == 1)
            res = -1 if mx > nU + 1e-6 else max(1, math.ceil(mx - 1e-6))
    _FC[key] = res
    return res

# ------------------------------------------------------------------ one setup (orbits on V) -> list of X
class VChars:
    """Galois classes of characters of V and the trace tables for a coefficient ring Z[zeta_u]."""
    def __init__(self, row, u):
        self.row, self.u = row, u
        self.du = phi(u)
        E = row.expV
        self.wts = [E // a for a in row.vinv]
        units = [s for s in range(1, E + 1) if math.gcd(s, E) == 1]
        seen, cls = set(), []
        for a in row.vel:
            if a in seen: continue
            orb = {tuple(s * x % m for x, m in zip(a, row.vinv)) for s in units}
            seen |= orb
            g = math.gcd(E, *[x * w for x, w in zip(a, self.wts)]) if any(a) else E
            w = E // g
            ev = np.array([(sum(x * y * wt for x, y, wt in zip(a, h, self.wts)) % E) // g for h in row.vel], dtype=np.int64)
            cls.append(dict(a=a, w=w, e=ev, M=u * w))
        cls.sort(key=lambda c: (c['w'], c['a']))
        self.cls = cls
        for c in cls:
            # the classes inside <psi_a> (characters trivial on ker psi_a), with the map e_a(h) -> e_b(h)
            ker = np.nonzero(c['e'] == 0)[0]
            rep = [int(np.nonzero(c['e'] == e)[0][0]) for e in range(c['w'])]
            c['sub'] = [(bi, c2['e'][rep]) for bi, c2 in enumerate(cls) if not c2['e'][ker].any()]
            c['TR'] = self.trace_table(c['w'])
    def trace_table(self, w):
        u, M = self.u, self.u * w
        dM, du = phi(M), self.du
        red_u = redmat(u)
        winv = pow(w, -1, u) if u > 1 else 0
        uinv = pow(u, -1, w) if w > 1 else 0
        TR = np.zeros((w, dM, du), dtype=np.int64)
        for e in range(w):
            for j in range(dM):
                Jx = (j - e * u) % M
                x = Jx * winv % u; y = Jx * uinv % w
                TR[e, j] = ramanujan(w, y) * red_u[x]
        return TR

def lam_basis(vc, c, orbs):
    """Z-basis of psi_a(orbit module): rows in Z[zeta_M] reduced coordinates."""
    u, w, M = vc.u, c['w'], c['M']
    R = Cyc.get(M)
    gens = []
    for o in orbs:
        cnt = np.bincount(c['e'][o], minlength=w)
        for i in range(vc.du):
            e = [0] * M
            for ee in range(w):
                if cnt[ee]: e[(i * w + ee * u) % M] += int(cnt[ee])
            gens.append(R.from_exp(e))
    return int_rowspan(gens)

def spectral_setup(row, u, orbs, Mx, n, k, class0, deadline, st, cap, norm=None):
    """Every X (nV, phi(u)) constant-on-orbits candidate: all character values have modulus^2 n (the trivial one
    from class0 if given), entries fibre values with total minimal support <= k."""
    vc = VChars(row, u)
    nV, du = row.nV, vc.du
    lists = []
    for ci, c in enumerate(vc.cls):
        if ci == 0 and class0 is not None:
            S = np.array([[x] for x in class0], dtype=np.int64)
        else:
            if all(len(o) == 1 for o in orbs):
                S = full_solutions(c['M'], n, deadline, st)
            else:
                Bas = lam_basis(vc, c, orbs)
                S = norm_solutions(c['M'], n, Bas, deadline, st)
        if norm is not None and len(S) and norm(c):
            # translation normal form: keep alpha only if it is the least among its zeta_w^j multiples
            Mc, w = c['M'], c['w']
            mu = Mc if Mc % 2 == 0 else 2 * Mc
            Rm = [np.array(root_mult(Mc, j * (mu // w)), dtype=np.int64) for j in range(1, w)]
            keep = [i for i, a in enumerate(S) if all(tuple(a) <= tuple(a @ Rj) for Rj in Rm)]
            S = S[keep]
        st.setdefault('sizes', []).append(len(S))
        if len(S) == 0: return []
        lists.append(S)
    # contributions: class ci, solution j, at e in Z_w: S[j] @ TR[e]  -> (N, w, du)
    contrib = [np.einsum('nj,ejd->ned', S, c['TR']) for S, c in zip(lists, vc.cls)]
    out = []
    chosen = [0] * len(vc.cls)
    red_cache = {}
    def stage_ok(ci):
        c = vc.cls[ci]; w = c['w']
        tot = np.zeros((w, du), dtype=np.int64)
        for (bi, idx) in c['sub']:
            tot += contrib[bi][chosen[bi]][idx]
        if (tot % w).any(): return False
        tot //= w
        Mx2 = Mx * (nV // w)
        if u == 1:
            q = np.abs(tot[:, 0])
            if (q > Mx2).any(): return False
            sa = int(q.sum())
            if sa > k or (k - sa) % 2: return False            # support: |q_e| + 2 m_e points in fibre e, k in all
            return int((2 * ((Mx2 - q) // 2)).sum()) >= k - sa
        for e in range(w):
            if fibre_supp(u, Mx2, tuple(int(t) for t in tot[e]), Mx2 * u) < 0: return False
        return True
    def leaf():
        tot = np.zeros((nV, du), dtype=np.int64)
        for ci, c in enumerate(vc.cls):
            tot += contrib[ci][chosen[ci]][c['e']]
        if (tot % nV).any(): return
        X = tot // nV
        if u == 1:
            q = np.abs(X[:, 0])
            if (q > Mx).any(): return
            sa = int(q.sum())
            if sa > k or (k - sa) % 2 or int((2 * ((Mx - q) // 2)).sum()) < k - sa: return
            out.append(X)
            if len(out) > cap: raise Cut('list too long')
            return
        supp = 0
        for h in range(nV):
            s = fibre_supp(u, Mx, tuple(int(t) for t in X[h]), row.nU)
            if s < 0: return
            supp += s
            if supp > k: return
        out.append(X)
        if len(out) > cap: raise Cut('list too long')
    # signature join for the last class when its stage is the whole of V (cyclic V): fast path
    def rec(ci):
        if ci == len(vc.cls): leaf(); return
        c = vc.cls[ci]; w = c['w']
        # residues needed: sum over sub classes (other than ci itself) + own contribution = 0 mod w, for each e
        base = np.zeros((w, du), dtype=np.int64)
        for (bi, idx) in c['sub']:
            if bi == ci: continue
            base += contrib[bi][chosen[bi]][idx]
        key = ((-base) % w).tobytes()
        if ci not in red_cache:
            dd = {}
            sig = contrib[ci] % w
            for j in range(len(sig)): dd.setdefault(sig[j].tobytes(), []).append(j)
            red_cache[ci] = dd
        for j in red_cache[ci].get(key, ()):
            if time.time() > deadline: raise Cut('time')
            chosen[ci] = j
            if stage_ok(ci): rec(ci + 1)
    rec(0)
    return out

def exact_ok(row, u, X, n, mu):
    """X X^(-1) = n + mu V exactly (X: (nV, phi(u)) ints)."""
    nV = row.nV; d = phi(u)
    a = np.zeros((nV, u)); a[:, :d] = X
    A = np.fft.fftn(a.reshape(row.vshape + (u,)))
    Rr = np.fft.ifftn(np.abs(A) ** 2).real; Ri = np.rint(Rr)
    if np.abs(Rr - Ri).max() > 1e-4: return False
    red = Ri.reshape(nV, u).astype(np.int64) @ redmat(u)
    target = np.full((nV, d), 0, dtype=np.int64); target[:, 0] = mu; target[0, 0] += n
    return bool((red == target).all())

# ------------------------------------------------------------------ replacements for join.py's list builders
def channel_list_spec(row, cl, deadline, caps):
    n, k, nV = row.n, row.k, row.nV
    u = cl['u']; d = phi(u)
    T = row.admissible(u)
    Tn = [t for t in T if t % row.expV != 1 % row.expV]
    info = dict(u=u, T=len(T), engine='spec')
    zero = tuple([0] * len(row.vinv))
    if not Tn or FORCE_FULL:
        mode, setups = 'C', [(zero, [np.array([h]) for h in range(nV)])]
    else:
        t0 = [t for t in Tn if math.gcd(t - 1, row.expV) == 1]
        if t0:
            mode = 'A'
            orbs = orbits_of_maps(nV, [row.mulV(t) for t in Tn])
            setups = [(zero, orbs)]
        else:
            mode = 'B'
            best = None
            for t in Tn[:60]:
                ncls = math.prod(math.gcd(t - 1, a) for a in row.vinv)
                norb = len(orbits_of_maps(nV, [row.mulV(t)]))
                if best is None or (norb, ncls) < best[0]: best = ((norb, ncls), t)
            t = best[1]
            setups = []
            for g in itertools.product(*[range(math.gcd(t - 1, a)) for a in row.vinv]):
                setups.append((g, orbits_of_maps(nV, [row.affV(t, g)])))
    info['mode'] = mode; info['orbits'] = max(len(o) for g, o in setups); info['classes'] = len(setups)
    st = {}
    sols = []
    try:
        for g, orbs in setups:
            for X in spectral_setup(row, u, orbs, row.nU // u, n, k, None, deadline, st, caps['cand_cap'] * 4):
                assert exact_ok(row, u, X, n, 0), 'spectral list gave a non-solution'
                # keep only X constant on the orbits (the normal form the join's list uses)
                if all((X[o] == X[o[0]]).all() for o in orbs): sols.append(X)
    except Cut as e:
        info['cut'] = str(e); info['spec'] = st
        return False, None, info
    info['spec'] = st; info['normal'] = len(sols)
    if not sols: return True, np.zeros((0, nV, d), dtype=np.int64), info
    S = np.unique(np.array(sols).reshape(len(sols), -1), axis=0).reshape(-1, nV, d)
    if mode == 'B' and len(S) * nV * nV * d <= 50_000_000:
        keep = np.ones(len(S), dtype=bool)
        for t2 in Tn[:12]:
            if t2 == t: continue
            mt = row.mulV(t2)
            for i in range(len(S)):
                if not keep[i]: continue
                Xt = S[i][mt]
                keep[i] = any((Xt == S[i][row.addV[a]]).all() for a in range(nV))
        S = S[keep]; info['filtered'] = int(len(S))
    if mode != 'C':
        if len(S) * nV > caps['cand_cap'] * 4:
            info['cut'] = 'list too long'; return False, None, info
        allX = S[:, row.addV, :].reshape(len(S) * nV, nV, d)
        allX = np.unique(allX.reshape(len(allX), -1), axis=0).reshape(-1, nV, d)
    else:
        allX = S
    info['all'] = int(len(allX))
    if len(allX) > caps['cand_cap']:
        info['cut'] = 'list too long'; return False, None, info
    return True, allX, info

def contraction_list_spec(row, deadline, caps, both_signs=True):
    n, k, lam, nU, nV = row.n, row.k, row.lam, row.nU, row.nV
    s2 = n + lam * row.v
    s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2: return True, []
    M = set(row.units())
    for q in prime_factors(n): M &= generated(q, row.expV)
    orbs = orbits_of_maps(nV, [row.mulV(t) for t in sorted(M)])
    signs = (s, -s) if (both_signs and s) else (s,)
    st = {}
    try:
        out = spectral_setup(row, 1, orbs, nU, n, k, list(signs), deadline, st, caps['contr_cap'])
    except Cut as e:
        STATS['contr'] = dict(cut=str(e), **st)
        return False, []
    res = []
    for X in out:
        c = X[:, 0]
        assert exact_ok(row, 1, X, n, lam * nU), 'spectral contraction is not a solution'
        if all((c[o] == c[o[0]]).all() for o in orbs): res.append(c.copy())
    STATS['contr'] = dict(st, count=len(res))
    return True, res

ORIG_CH, ORIG_CO = J.channel_list_raw, J.contraction_list

def install(hybrid_sec=0.0):
    """Replace join.py's list builders. hybrid_sec > 0: try the original enumeration for that long first."""
    def ch(row, cl, deadline, caps):
        if hybrid_sec > 0:
            try:
                ok, X, info = ORIG_CH(row, cl, min(deadline, time.time() + hybrid_sec), caps)
                if ok: return ok, X, info
            except Cut: pass
        return channel_list_spec(row, cl, deadline, caps)
    def co(row, deadline, caps, both_signs=True):
        if hybrid_sec > 0:
            ok, L = ORIG_CO(row, min(deadline, time.time() + hybrid_sec), caps, both_signs)
            if ok: return ok, L
        return contraction_list_spec(row, deadline, caps, both_signs)
    J.channel_list_raw, J.contraction_list = ch, co
