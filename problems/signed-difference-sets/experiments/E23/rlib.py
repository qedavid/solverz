# Tools of this review (independent of scratch/lander/*.py; exact integer arithmetic only, no FFT).
# Group Gamma = Z_{m1} x ... x Z_{mr} (odd order), orbits of x -> 2x, orbit-level structure constants,
# complete enumeration of 2-invariant integer functions f with  f f* = n + mu*Gamma.
import math
import numpy as np

def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def divisors_of(n):
    ds = [1]
    for p, e in factorize(n).items():
        ds = [d * p**i for d in ds for i in range(e + 1)]
    return sorted(ds)

def mult_order(a, m):
    if m == 1:
        return 1
    assert math.gcd(a, m) == 1
    o, x = 1, a % m
    while x != 1:
        x = x * a % m
        o += 1
    return o

class Gamma:
    def __init__(self, mods):
        self.mods = tuple(mods)
        self.N = math.prod(mods)
        N = self.N
        coords = np.array(np.unravel_index(np.arange(N), self.mods)).T  # N x r
        self.coords = coords
        m = np.array(self.mods)
        self.dbl = np.ravel_multi_index(((2 * coords) % m).T, self.mods)
        orb = -np.ones(N, dtype=np.int64)
        orbs = []
        for x in range(N):
            if orb[x] < 0:
                y = x
                o = []
                while orb[y] < 0:
                    orb[y] = len(orbs)
                    o.append(y)
                    y = int(self.dbl[y])
                assert y == x
                orbs.append(o)
        self.orb = orb
        self.orbs = orbs
        self.sizes = [len(o) for o in orbs]
        self.reps = [o[0] for o in orbs]
        assert orbs[0] == [0]
        # structure constants: M[k][i][j] = #{(x,y) in O_i x O_j : x - y = rep_k}
        r = len(orbs)
        M = np.zeros((r, r, r), dtype=np.int64)
        for k, g in enumerate(self.reps):
            gc = coords[g]
            y = np.ravel_multi_index(((coords - gc) % m).T, self.mods)   # y = x - g
            np.add.at(M[k], (orb, orb[y]), 1)
        self.M = M

    def spread(self, vec):
        return np.asarray(vec, dtype=np.int64)[self.orb]

    def autocorr(self, vec):
        v = np.asarray(vec, dtype=np.int64)
        return np.einsum("i,kij,j->k", v, self.M, v)

    def autocorr_brute(self, vec):
        # independent of the structure constants: plain convolution on the group, at every group element
        f = self.spread(vec)
        m = np.array(self.mods)
        out = np.zeros(self.N, dtype=np.int64)
        for g in range(self.N):
            y = np.ravel_multi_index(((self.coords - self.coords[g]) % m).T, self.mods)
            out[g] = int(np.dot(f, f[y]))
        return out

def enum_lin_quad(sizes, T1, T2, lo, hi):
    # all integer vectors v, lo <= v_i <= hi, sum s_i v_i = T1, sum s_i v_i^2 = T2 (exact, complete).
    # Order of variables: as given. Pruning: Cauchy-Schwarz on the remaining variables (necessary condition only).
    r = len(sizes)
    suf = [0] * (r + 1)
    for i in range(r - 1, -1, -1):
        suf[i] = suf[i + 1] + sizes[i]
    out = []
    v = [0] * r
    def rec(i, t1, t2):
        if i == r:
            if t1 == 0 and t2 == 0:
                out.append(tuple(v))
            return
        if t2 < 0 or t1 * t1 > suf[i] * t2:
            return
        s = sizes[i]
        b = math.isqrt(t2 // s)
        for x in range(max(lo, -b), min(hi, b) + 1):
            v[i] = x
            rec(i + 1, t1 - s * x, t2 - s * x * x)
        v[i] = 0
    rec(0, T1, T2)
    return out

def all_invariant(G, n, mu, total, lo, hi):
    # all 2-invariant integer f on G (orbit vectors, in the orbit order of G) with lo <= f <= hi, sum f = total and
    # f f* = n + mu*G. Enumerates z = f - c (c = floor(total/N)) on its ellipsoid, largest orbits first.
    N = G.N
    assert total * total == n + mu * N, "parameters inconsistent"
    c = total // N
    T1 = total - c * N
    T2 = (n + mu) - 2 * c * total + c * c * N
    perm = sorted(range(len(G.sizes)), key=lambda i: -G.sizes[i])
    sizes = [G.sizes[i] for i in perm]
    cands = enum_lin_quad(sizes, T1, T2, lo - c, hi - c)
    sols = []
    for z in cands:
        f = [0] * len(sizes)
        for pos, i in enumerate(perm):
            f[i] = z[pos] + c
        ac = G.autocorr(f)
        if ac[0] == n + mu and all(int(a) == mu for a in ac[1:]):
            sols.append(tuple(f))
    return sols, len(cands)

def family(t):
    # the LMS p=2 family for n=4^t, derived from (v,k,lambda) directly (not from the w0,w1 formulas of the notes)
    n = 4**t
    R = 2**t
    out = []
    for m in divisors_of(n - 1):
        num = n * (n - 1)
        assert num % (4 * m) == 0
        w = num // (4 * m) + n + m
        k, lam = n + 2 * m, 2 * m
        assert lam * (2 * w - 1) == k * (k - 1) and w % 2 == 1
        d0, d1 = (k + R) // 2, (k - R) // 2
        assert d0 * d1 == m * w and math.gcd(d0, d1) == 1
        w0, w1 = math.gcd(w, d0), math.gcd(w, d1)
        assert w0 * w1 == w
        out.append(dict(t=t, n=n, R=R, m=m, w=w, v=2 * w, k=k, lam=lam, d0=d0, d1=d1, w0=w0, w1=w1))
    return out

def pairs_on(P, mods, verbose=True):
    # all (a, b) = contractions of (D_0, D_1) to Gamma = prod Z_mods that are 2-invariant (Lemma M):
    # 0 <= a, b <= ker,  W = a-b: WW* = n, sum 2^t;  X = a+b: XX* = n + 2*lam*ker*Gamma, sum k.
    G = Gamma(mods)
    n, R, k, lam, w = P["n"], P["R"], P["k"], P["lam"], P["w"]
    assert w % G.N == 0
    ker = w // G.N
    Ws, cw = all_invariant(G, n, 0, R, -ker, ker)
    Xs, cx = all_invariant(G, n, 2 * lam * ker, k, 0, 2 * ker)
    sols = []
    for W in Ws:
        for X in Xs:
            if any((x - y) % 2 for x, y in zip(X, W)):
                continue
            a = [(x + y) // 2 for x, y in zip(X, W)]
            b = [(x - y) // 2 for x, y in zip(X, W)]
            if min(a) < 0 or min(b) < 0 or max(a) > ker or max(b) > ker:
                continue
            sols.append((tuple(a), tuple(b)))
    if verbose:
        print(f"   Gamma={mods} N={G.N} ker={ker} orbits={len(G.sizes)} sizes={sorted(set(G.sizes))}: "
              f"W cand/ok={cw}/{len(Ws)}  X cand/ok={cx}/{len(Xs)}  pairs={len(sols)}", flush=True)
    return G, Ws, Xs, sols
