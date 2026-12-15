"""Independent re-check of F2's MF multiplier groups (shares no code with F2). Exact integer arithmetic only.
Group H = Z_f1 x ... x Z_fr, elements indexed by np.ravel_multi_index."""
import math, itertools, re, csv, sys, os
import numpy as np

def factor(n):
    out = {}; p = 2
    while p * p <= n:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def cyc(p, e):
    """<p> in (Z/e)^*."""
    s = {1 % e}; x = p % e
    while x not in s: s.add(x); x = x * p % e
    return frozenset(s)

def closure(gens, e):
    s = {1 % e}; fr = [1 % e]
    while fr:
        x = fr.pop()
        for g in gens:
            y = x * g % e
            if y not in s: s.add(y); fr.append(y)
    return frozenset(s)

class Grp:
    def __init__(s, f):
        s.f = tuple(f); s.N = math.prod(f); s.ex = math.lcm(*f)
        s.co = np.array(list(itertools.product(*[range(a) for a in f])), dtype=np.int64).reshape(s.N, len(f))
        assert all(np.ravel_multi_index(tuple(s.co[i]), s.f) == i for i in (0, s.N - 1))
        s._perm = {}; s._add = None; s._neg = None
    def idx(s, c):  # c: (M, r) array
        return np.ravel_multi_index(tuple((c % np.array(s.f)).T), s.f)
    def perm(s, t):
        t %= s.ex
        if t not in s._perm: s._perm[t] = s.idx(s.co * t)
        return s._perm[t]
    def add(s):
        if s._add is None:
            s._add = np.array([s.idx(s.co + s.co[i]) for i in range(s.N)], dtype=np.int32)  # add[i][j] = x_i + x_j
        return s._add
    def neg(s):
        if s._neg is None: s._neg = s.idx(-s.co)
        return s._neg
    def orbits(s, U):
        lab = -np.ones(s.N, dtype=np.int64); orbs = []
        P = [s.perm(t) for t in U]
        for i in range(s.N):
            if lab[i] >= 0: continue
            o = sorted({int(p[i]) for p in P})
            for j in o: lab[j] = len(orbs)
            orbs.append(o)
        return orbs, lab
    def sigma(s, T):  # T: dict idx -> coeff; sum functional in H
        c = np.zeros(len(s.f), dtype=np.int64)
        for i, a in T.items(): c += a * s.co[i]
        return tuple(int(x) for x in c % np.array(s.f))
    def autocorr(s, T):  # dense integer vector of T T^(-1)
        A = s.add(); ng = s.neg(); out = np.zeros(s.N, dtype=np.int64)
        items = list(T.items())
        for i, a in items:
            for j, b in items:
                out[A[i, ng[j]]] += a * b
        return out
    def mulmod(s, X, T, p):  # X dense mod p, T sparse dict
        A = s.add(); out = np.zeros(s.N, dtype=np.int64)
        for j, b in T.items():
            out[A[:, j]] = (out[A[:, j]] + b * X) % p
        return out

def enum_T(G, mp, lo, cap=3_000_000):
    """All T in Z[H] constant on orbits of M_S(mp), sum mp, sum of squares mp^2, coeffs >= -lo, T T^(-1) = mp^2.
    Returns (list of dicts, complete)."""
    ex = G.ex
    MS = None
    for p in factor(mp):
        c = cyc(p, ex); MS = c if MS is None else MS & c
    orbs, _ = G.orbits(MS)
    orbs = [o for o in orbs if len(o) <= mp * mp]
    orbs.sort(key=lambda o: -len(o))          # largest first (F2 sorts smallest first)
    w = [len(o) for o in orbs]
    sols = []; nodes = [0]; B = mp * mp
    vals = [0] * len(orbs)
    def rec(i, bud, rem):  # rem = mp - sum so far
        nodes[0] += 1
        if nodes[0] > cap: raise OverflowError
        if bud == 0:
            if rem == 0:
                T = {}
                for o, a in zip(orbs, vals):
                    if a:
                        for x in o: T[x] = a
                ac = G.autocorr(T)
                if ac[0] == B and not ac[1:].any(): sols.append(T)
            return
        if i == len(orbs) or abs(rem) > bud or (bud - rem) % 2: return
        wi = w[i]
        amax = math.isqrt(bud // wi)
        for a in range(-min(lo, amax), amax + 1):
            vals[i] = a
            rec(i + 1, bud - wi * a * a, rem - wi * a)
        vals[i] = 0
    try:
        rec(0, B, mp); return sols, True
    except OverflowError:
        return sols, False

P1, P2 = 2147483629, 2147483587   # primes < 2^31
def norm_identity_fails(G, T, t, mp):
    """True iff prod_{j<d} T^(t^j) != mp^d (proved by a residue mod P1 or P2 differing). d = ord(t) mod exp H."""
    d = len(cyc(t, G.ex))
    for p in (P1, P2):
        X = np.zeros(G.N, dtype=np.int64); X[0] = 1
        u = 1
        for j in range(d):
            pu = G.perm(u)
            Tu = {int(pu[i]): a for i, a in T.items()}
            X = G.mulmod(X, Tu, p); u = u * t % G.ex
        tgt = np.zeros(G.N, dtype=np.int64); tgt[0] = pow(mp, d, p)
        if (X != tgt).any(): return True
    return False

def mf_group(v, k, lam, fH, log=None, cap=1_000_000):
    """Proven multiplier group of the normalised coset sums D_H on H = Z_fH (|K| = v/|H|). Returns (M0, M+, notes, opens)."""
    n = k - lam; s2 = n + lam * v; s = math.isqrt(s2); assert s * s == s2, "s^2 != n + lam v"
    mu = lam + v - 2 * s; G = Grp(fH); vH = G.N; K = v // vH; assert v % vH == 0
    assert math.gcd(vH, n) == 1
    ex = G.ex; F = factor(n); primes = sorted(F)
    def Mof(ps):
        M = None
        for p in ps:
            c = cyc(p, ex); M = c if M is None else M & c
        return M
    M0 = Mof(primes); cur = set(M0); notes = []; opens = []
    selfc = {p: ((ex - 1) % ex) in cyc(p, ex) for p in primes}
    cache = {}
    for r in range(1, len(primes)):
        for P in itertools.combinations(primes, r):
            MP = Mof(P)
            if MP <= cur: continue
            n1 = math.prod(p ** F[p] for p in P); m = n // n1
            msc = math.prod(p ** F[p] for p in primes if p not in P and selfc[p]); mp = m // msc
            lo = (K * mu) // (n1 * msc)
            if n1 > K * mu: why = 'pos'
            elif mp == 1: why = 'sc'
            elif mp * mp > 400: opens.append(f'n1={n1} mp={mp} SKIP(budget>400)'); continue
            else:
                key = (mp, min(lo, mp))
                if key not in cache: cache[key] = enum_T(G, mp, min(lo, mp), cap)
                L, comp = cache[key]
                if not comp: opens.append(f'n1={n1} mp={mp} CUT'); continue
                Ln = [T for T in L if G.sigma(T) == tuple([0] * len(fH)) and T != {0: mp}]
                if not Ln: why = f'comp{mp}(all={len(L)},norm=0)'
                else:
                    got = [t for t in sorted(MP) if t not in cur and all(norm_identity_fails(G, T, t, mp) for T in Ln)]
                    if got:
                        notes.append(f'n1={n1} mp={mp} norm({len(Ln)} T) proved {len(got)} of {len(MP)}')
                        cur = set(closure(list(cur) + got, ex))
                    if not MP <= cur: opens.append(f'n1={n1} mp={mp} {len(Ln)} T left')
                    continue
            notes.append(f'n1={n1} m={m} mp={mp} {why}')
            cur = set(closure(list(cur | MP), ex))
    return frozenset(M0), frozenset(cur), notes, opens, G

def mann_dead(n, Mp, ex):
    """Extended Mann test at every character order w | ex, w >= 3: q^e || n, e odd, -1 in <q, M+> mod w."""
    out = []
    for w in range(3, ex + 1):
        if ex % w: continue
        for q, e in factor(n).items():
            if e % 2 and (w - 1) in closure([q % w] + [t % w for t in Mp], w): out.append((w, q))
    return out
