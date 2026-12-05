# Independent relative-rigidity test for K = K_{rs} (2 a primitive root mod r, e = gcd(r-1, ord_s 2) = 3, s = 7 mod 8,
# g_s = 2), written without FAM2's code: K = F K3, F = Q(sqrt(-s)), K3 the cyclic cubic field of conductor N = rs in
# which 2 splits. K3 = Q(theta), theta a root of a cubic found (a) numerically from the cubic Gauss periods (small N)
# or (b) from 4N = L^2 + 27 M^2 (Z[omega] factorization), the 2-split candidate. O_K = Z[theta] + omega Z[theta]
# + (sqrt(-s)/s) P3^2 (P3 the prime of K3 over s; s totally ramified in K), checked by det(T2 Gram) = s N^4 = |disc K|.
# For every valuation pattern over 2 (6 primes = (2-adic root of the cubic, 2-adic root of omega)), up to cyclic
# shifts and negation: HNF mod 2^(2t), exact integral LLL (Cohen 2.6.7), Fincke-Pohst (float, radius + 1e-6,
# exact T2 test at the leaves): all z with T2(z) = 6 * 4^t, i.e. all |sigma z| = 2^t.
import sys, math, itertools, time
from fractions import Fraction as Fr
from r135lib import lowprio, least_c, probable_prime, factor

def polyval(c, x, m=None):
    r_ = 0
    for a in reversed(c): r_ = r_ * x + a if m is None else (r_ * x + a) % m
    return r_

def cubic_numeric(r, s):
    N = r * s
    ind_r, x = {}, 1
    for k in range(r - 1): ind_r[x] = k; x = x * 2 % r
    assert len(ind_r) == r - 1
    g = next(g for g in range(2, s) if len({pow(g, k, s) for k in range(s - 1)}) == s - 1)
    ind_s, x = {}, 1
    for k in range(s - 1): ind_s[x] = k; x = x * g % s
    b = (-pow(ind_s[2] % 3, -1, 3)) % 3               # chi(x) = ind_r(x) + b ind_s(x) mod 3, chi(2) = 0
    th = [0.0, 0.0, 0.0]
    for x in range(1, N):
        if x % r and x % s: th[(ind_r[x % r] + b * ind_s[x % s]) % 3] += math.cos(2 * math.pi * x / N)
    e = [sum(th), th[0] * th[1] + th[0] * th[2] + th[1] * th[2], th[0] * th[1] * th[2]]
    E = [round(v) for v in e]
    assert max(abs(v - w) for v, w in zip(e, E)) < 1e-3, e
    return [-E[2], E[1], -E[0], 1]                   # low -> high

def zomega_gcd_prime(p):
    """(a, b) with a^2 - a b + b^2 = p (norm of a + b w, w^2 + w + 1 = 0), p = 1 mod 3: gcd(p, x - w) in Z[w]."""
    x = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)   # cube root of 1
    def nrm(u): return u[0] * u[0] - u[0] * u[1] + u[1] * u[1]
    def mul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])
    def divround(u, v):  # nearest to u / v: u conj(v) / N(v), conj(a + b w) = (a - b) - b w
        num = mul(u, (v[0] - v[1], -v[1])); n = nrm(v)
        return (round(Fr(num[0], n)), round(Fr(num[1], n)))
    A, B = (p, 0), (x, -1)
    while B != (0, 0):
        q = divround(A, B); qb = mul(q, B)
        A, B = B, (A[0] - qb[0], A[1] - qb[1])
    assert nrm(A) == p
    return A, mul, nrm

def cubic_formula_candidates(r, s):
    """for each pi = pi_s * (pi_r or conj pi_r): 2 pi = L + 3 M sqrt(-3) with L = 1 mod 3 (some associate);
    cubic X^3 - X^2 + (1 - N)/3 X - (N (L + 3) - 1)/27."""
    N = r * s
    ps, mul, nrm = zomega_gcd_prime(s); pr, _, _ = zomega_gcd_prime(r)
    out = set()
    for prr in (pr, (pr[0] - pr[1], -pr[1])):
        pi = mul(ps, prr)
        for unit in [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]:
            a, b = mul(pi, unit)                     # a + b w = (2a - b)/2 + (b/2) sqrt(-3)
            L, M3 = 2 * a - b, b
            if M3 % 3 == 0 and L % 3 == 1:
                assert L * L + 3 * M3 * M3 == 4 * N
                c3 = N * (L + 3) - 1
                if c3 % 27 == 0: out.add((L, abs(M3) // 3))
    return [((L, M), [(N * (L + 3) - 1) // 27, (1 - N) // 3, -1, 1]) for (L, M) in sorted(out)]

def roots_2adic(c, prec):
    cand = [x for x in (0, 1) if polyval(c, x) % 2 == 0]
    for k in range(1, prec + 24):
        cand = [y for x in cand for y in (x, x + (1 << k)) if polyval(c, y) % (1 << (k + 1)) == 0]
        assert len(cand) <= 4096
    return sorted({x % (1 << prec) for x in cand})

def disc_cubic(c):
    d, cc, b, a = c
    return b * b * cc * cc - 4 * a * cc ** 3 - 4 * b ** 3 * d - 27 * a * a * d * d + 18 * a * b * cc * d

def setup(r, s, t, poly, LM):
    """O_K basis (coordinates: A, B in K3 in the power basis of theta, z = A + B omega), T2 Gram, 2-adic embeddings."""
    N = r * s; PREC = 2 * t + 2; X = 96; nw = (1 + s) // 4
    e1, e2 = -poly[2], poly[1]; psum = [3, e1, e1 * e1 - 2 * e2]
    def red(p):
        p = [Fr(x) for x in p] + [Fr(0)] * max(0, 3 - len(p))
        for d in range(len(p) - 1, 2, -1):
            co = p[d]; p[d] = Fr(0)
            for i in range(3): p[d - 3 + i] -= co * poly[i]
        return p[:3]
    def mul(a, b):
        out = [Fr(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): out[i + j] += x * y
        return red(out)
    def add(a, b, k=1): return [x + k * y for x, y in zip(a, b)]
    def tr(a): return sum(x * y for x, y in zip(red(a), psum))
    def isroot(a):
        a2 = mul(a, a); a3 = mul(a2, a)
        return all(v == 0 for v in add(add(add(a3, a2, -1), a, Fr(poly[1])), [Fr(poly[0]), 0, 0]))
    # sigma(theta) from the Gauss-sum identities: v = 1 - 3 theta, sigma(v) = (2N - v^2 + ((L - 3M)/2) v) / (3M);
    # whatever its origin, it is checked exactly below (root, order 3, trace 1)
    L, M = LM
    for Ms in (M, -M):
        u0 = [Fr(1), Fr(-3), Fr(0)]                   # v = 1 - 3 theta (sign fixed numerically on K_91, K_133)
        u1 = [x / (3 * Ms) for x in add(add([Fr(2 * N), 0, 0], mul(u0, u0), -1), [Fr(L - 3 * Ms, 2) * x for x in u0])]
        th1 = [(1 - u1[0]) / 3, -u1[1] / 3, -u1[2] / 3]
        th0 = [Fr(0), Fr(1), Fr(0)]
        def sig(a):     # a(theta) -> a(theta1)
            out = [Fr(0)] * 3; pw = [Fr(1), Fr(0), Fr(0)]
            for c in a:
                out = add(out, pw, c); pw = mul(pw, th1)
            return out
        th2 = sig(th1)
        if isroot(th1) and th1 != th0 and isroot(th2) and sig(th2) == th0 and add(add(th0, th1), th2) == [1, 0, 0]:
            break
    else:
        raise AssertionError("sigma not found")
    nib = [th0, th1, th2]
    Tn = [[tr(mul(x, y)) for y in nib] for x in nib]
    assert det(Tn) == N * N, "periods are not an integral basis of K3"
    # NIB coordinates of a K3 element (power basis -> NIB): solve
    Minv = inv3([[nib[m][i] for m in range(3)] for i in range(3)])
    def nibc(a): return [sum(Minv[m][i] * a[i] for i in range(3)) for m in range(3)]
    rs_ = [x for x in range(s) if all(polyval(poly, Y) % s == ((Y - x) ** 3) % s for Y in range(3))]
    assert len(rs_) == 1 and disc_cubic(poly) % (s * s * N * N) != 0, "Z[theta] not s-maximal"
    sq = mul([Fr(-rs_[0]), Fr(1)], [Fr(-rs_[0]), Fr(1)])
    P2 = [[Fr(s) * x for x in nb] for nb in nib] + [mul(sq, nb) for nb in nib]
    gens = []
    for m in range(3):
        e = [0] * 6; e[m] = s; gens.append(e); e = [0] * 6; e[3 + m] = s; gens.append(e)
    for g in P2:          # (2 omega - 1) g / s, times s: A = -g, B = 2 g
        c = nibc(g); assert all(x.denominator == 1 for x in c)
        gens.append([-int(x) for x in c] + [2 * int(x) for x in c])
    Bs = hnf(gens, 6)
    basis = []           # as (A, B) in the power basis
    for v in Bs:
        A = [Fr(0)] * 3; B = [Fr(0)] * 3
        for m in range(3):
            A = add(A, nib[m], Fr(v[m], s)); B = add(B, nib[m], Fr(v[3 + m], s))
        basis.append((A, B))
    def T2(x, y):
        (A1, B1), (A2, B2) = x, y
        return 2 * tr(mul(A1, A2)) + tr(mul(A1, B2)) + tr(mul(B1, A2)) + 2 * nw * tr(mul(B1, B2))
    G = [[T2(x, y) for y in basis] for x in basis]
    assert all(v.denominator == 1 for row in G for v in row)
    G = [[int(v) for v in row] for row in G]
    assert det(G) == s * N ** 4, "O_K basis wrong"
    rho = roots_2adic(poly, PREC + X); assert len(rho) == 3
    om = roots_2adic([nw, -1, 1], PREC + X); assert len(om) == 2
    big = 1 << (PREC + X); mod = 1 << PREC
    def ev(a, x):         # 2-adic value of a(theta) at theta = x, a 2-adic integer by integrality
        tot = sum(a[i] * x ** i for i in range(3))
        num, den = tot.numerator, tot.denominator
        v = (den & -den).bit_length() - 1; odd = den >> v
        num = num * pow(odd, -1, big) % big
        assert num % (1 << v) == 0
        return (num >> v) % mod
    Phi = [[(ev(A, rho[j]) + ev(B, rho[j]) * om[e]) % mod for (A, B) in basis] for j in range(3) for e in range(2)]
    def zzbar(z):         # z = (A, B): A^2 + A B + nw B^2
        A, B = z
        return add(add(mul(A, A), mul(A, B)), mul(B, B), nw)
    return dict(N=N, basis=basis, G=G, Phi=Phi, PREC=PREC, s=s, zzbar=zzbar, add=add)

def inv3(Mx):
    n = 3; A = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(Mx)]
    for i in range(n):
        p = next(k for k in range(i, n) if A[k][i] != 0); A[i], A[p] = A[p], A[i]
        pv = A[i][i]; A[i] = [x / pv for x in A[i]]
        for k in range(n):
            if k != i and A[k][i] != 0:
                f = A[k][i]; A[k] = [x - f * y for x, y in zip(A[k], A[i])]
    return [row[n:] for row in A]

def hnf(gens, n):
    """row-style HNF (upper triangular) of the Z-span of gens (full rank)."""
    rows = [list(g) for g in gens]; out = []
    for col in range(n):
        rows = [r_ for r_ in rows if any(r_)]
        piv = None; rest = []
        for r_ in rows:
            if r_[col] == 0: rest.append(r_); continue
            if piv is None: piv = r_; continue
            a, b = piv[col], r_[col]
            g, x, y = egcd(a, b)
            newp = [x * p + y * q for p, q in zip(piv, r_)]
            r2 = [(b // g) * p - (a // g) * q for p, q in zip(piv, r_)]
            piv = newp; rest.append(r2)
        assert piv is not None
        if piv[col] < 0: piv = [-x for x in piv]
        out.append(piv); rows = rest
    return out

def egcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b; a, b = b, a - q * b; x0, x1 = x1, x0 - q * x1; y0, y1 = y1, y0 - q * y1
    return a, x0, y0

def det(M):
    M = [[Fr(x) for x in row] for row in M]; n = len(M); d = Fr(1)
    for i in range(n):
        p = next((k for k in range(i, n) if M[k][i] != 0), None)
        if p is None: return 0
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]
        for k in range(i + 1, n):
            f = M[k][i] / M[i][i]
            M[k] = [a - f * b for a, b in zip(M[k], M[i])]
    return d

def impose(gens, phi, n):
    mod = 1 << n
    vals = [sum(a * b for a, b in zip(v, phi)) % mod for v in gens]
    vv = [n if x == 0 else (x & -x).bit_length() - 1 for x in vals]
    j = min(range(len(gens)), key=lambda i: vv[i])
    if vv[j] >= n: return gens
    u = pow(vals[j] >> vv[j], -1, mod); out = []
    for i, v in enumerate(gens):
        if i == j: continue
        q = ((vals[i] >> vv[j]) * u) % (1 << (n - vv[j]))
        out.append([a - q * b for a, b in zip(v, gens[j])])
    out.append([b << (n - vv[j]) for b in gens[j]])
    return out

def lattice_I(Phi, ns):
    D = 1 << max(max(ns), 1)
    DI = [[D if i == j else 0 for i in range(6)] for j in range(6)]
    gens = [[1 if i == j else 0 for i in range(6)] for j in range(6)]
    for phi, n in zip(Phi, ns):
        gens = impose(gens + DI, phi, n)
        gens = [[x % D for x in v] for v in gens]; gens = [v for v in gens if any(v)]
    B = hnf(gens + DI, 6)
    assert math.prod(B[i][i] for i in range(6)) == 1 << sum(ns)
    for v in B:
        for phi, n in zip(Phi, ns): assert sum(a * b for a, b in zip(v, phi)) % (1 << n) == 0
    return B

def lll(B, G, num=99, den=100):
    n = len(B); b = [list(v) for v in B]
    def ip(x, y): return sum(x[i] * sum(G[i][j] * y[j] for j in range(6)) for i in range(6))
    d = [0] * (n + 1); d[0] = 1; lam = [[0] * n for _ in range(n)]
    d[1] = ip(b[0], b[0]); k, kmax = 1, 0
    def red(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            b[k] = [x - q * y for x, y in zip(b[k], b[l])]
            lam[k][l] -= q * d[l + 1]
            for i in range(l): lam[k][i] -= q * lam[l][i]
    while k < n:
        if k > kmax:
            kmax = k
            for j in range(k + 1):
                u = ip(b[k], b[j])
                for i in range(j): u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k: lam[k][j] = u
                else: d[k + 1] = u
        red(k, k - 1)
        if den * d[k + 1] * d[k - 1] < num * d[k] * d[k] - den * lam[k][k - 1] ** 2:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1): lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            la = lam[k][k - 1]; Bv = (d[k - 1] * d[k + 1] + la * la) // d[k]
            for i in range(k + 1, kmax + 1):
                tt = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - la * tt) // d[k]
                lam[i][k - 1] = (Bv * tt + la * lam[i][k]) // d[k + 1]
            d[k] = Bv; k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1): red(k, l)
            k += 1
    return b

def short_vectors(B, G, E):
    """all integer combinations x of rows of B with x G x^T == E exactly (float search, radius E (1 + 1e-6))."""
    n = len(B)
    GB = [[sum(G[i][j] * v[j] for j in range(6)) for i in range(6)] for v in B]
    Q = [[float(sum(B[a][i] * GB[c][i] for i in range(6))) for c in range(n)] for a in range(n)]
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            sm = Q[i][j] - sum(L[i][k] * L[j][k] for k in range(j))
            L[i][j] = math.sqrt(sm) if i == j else sm / L[j][j]
    qd = [L[i][i] ** 2 for i in range(n)]
    mu = [[L[j][i] / L[i][i] for j in range(n)] for i in range(n)]      # mu[i][j], j > i
    R2 = E * (1 + 1e-6); y = [0] * n; out = []
    def rec(i, rem):
        c = -sum(mu[i][j] * y[j] for j in range(i + 1, n))
        w = math.sqrt(max(rem, 0.0) / qd[i]) + 1e-6
        for x in range(math.ceil(c - w), math.floor(c + w) + 1):
            tt = rem - qd[i] * (x - c) ** 2
            if tt < -1e-6 * R2: continue
            y[i] = x
            if i == 0:
                v = [sum(y[k] * B[k][m] for k in range(n)) for m in range(6)]
                if any(v) and sum(v[a] * sum(G[a][c2] * v[c2] for c2 in range(6)) for a in range(6)) == E:
                    out.append(v)
            else:
                rec(i - 1, tt)
        y[i] = 0
    rec(n - 1, R2)
    return out

def run(r, s, t, poly, LM, shard=(0, 1), log=sys.stdout, filt=True):
    S = setup(r, s, t, poly, LM)
    c0F = (least_c(s, 3 * t) or 10 ** 9) if filt else 1
    E = 6 * 4 ** t
    pats = []
    for c in itertools.product(range(-t, t + 1), repeat=3):
        if c0F > 1 and sum(c) % c0F: continue
        orb = {c[i:] + c[:i] for i in range(3)} | {tuple(-x for x in (c[i:] + c[:i])) for i in range(3)}
        if c == min(orb): pats.append((c, len(orb)))
    total = 0; outside = []; t0 = time.time()
    for idx, (c, osz) in enumerate(pats):
        if idx % shard[1] != shard[0]: continue
        ns = [t + c[0], t - c[0], t + c[1], t - c[1], t + c[2], t - c[2]]
        B = lll(lattice_I(S['Phi'], ns), S['G'])
        sols = short_vectors(B, S['G'], E)
        total += len(sols) * osz
        for v in sols:
            A = [Fr(0)] * 3; Bq = [Fr(0)] * 3
            for i in range(6):
                A = S['add'](A, S['basis'][i][0], v[i]); Bq = S['add'](Bq, S['basis'][i][1], v[i])
            assert S['zzbar']((A, Bq)) == [4 ** t, 0, 0]
            if any(x != 0 for x in (A[1], A[2], Bq[1], Bq[2])): outside.append((c, A, Bq))
        if idx % 5000 == 0: print(f"  {idx}/{len(pats)} patterns, {time.time() - t0:.0f}s", file=log, flush=True)
    print(f"r={r} s={s} t={t} shard {shard}: c0(F) = {c0F if c0F < 10**9 else '>3t'}, canonical patterns "
          f"{len(pats)} (this shard {len(range(shard[0], len(pats), shard[1]))}); elements with all |sigma z| = 2^t "
          f"(orbit-weighted): {total}; outside F: {len(outside)} {outside[:3]} ({time.time() - t0:.0f}s)", file=log, flush=True)
    return total, outside

def field(r, s, t):
    """the cubic (numeric periods if N small, checked against the formula; else the 2-split formula cubic)."""
    fc = cubic_formula_candidates(r, s)
    split = [(LM, p) for (LM, p) in fc if len(roots_2adic(p, 2 * t + 2)) == 3]
    assert len(split) == 1, fc
    LM, poly = split[0]
    if r * s < 10 ** 7:
        pn = cubic_numeric(r, s); assert pn == poly, (pn, poly)
        how = "numeric periods = 2-split formula cubic"
    else:
        how = "2-split formula cubic"
    return LM, poly, how

if __name__ == "__main__":
    lowprio()
    mode = sys.argv[1]
    if mode == "small":
        for (r, s) in [(13, 7), (19, 7), (37, 7)]:
            for t in (1, 2, 3):
                LM, poly, how = field(r, s, t)
                if t == 1: print(f"K_{r*s}: cubic {poly}, (L, M) = {LM} ({how})", flush=True)
                run(r, s, t, poly, LM)
    elif mode == "run":
        r, s, t, i, n = map(int, sys.argv[2:7])
        LM, poly, how = field(r, s, t)
        print(f"K_{r*s}: cubic {poly}, (L, M) = {LM} ({how})", flush=True)
        run(r, s, t, poly, LM, shard=(i, n), filt=(len(sys.argv) < 8))
