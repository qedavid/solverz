"""Refuter R4Q: own L1 (min/max) and L2 (exact) count with signs over coset orbits."""
import sys, math
import numpy as np
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from grp import *

def mults_R(e, v, n, p):
    """C73 group mod e (p || n, p || v): t = 1 mod p, t = p^f mod e/p, t = q^f mod e for primes q != p of n (q prime to v)."""
    if not (n % p == 0 and n % (p * p) != 0 and v % p == 0 and v % (p * p) != 0): return None
    eV = e // p
    S = {t for t in range(e) if math.gcd(t, e) == 1 and t % p == 1}
    pw, t = set(), 1 % eV
    while t not in pw: pw.add(t); t = t * p % eV
    S = {t for t in S if t % eV in pw}
    for q in primes_of(n):
        if q == p: continue
        if v % q == 0: return None
        qw, t = set(), 1 % e
        while t not in qw: qw.add(t); t = t * q % e
        S &= qw
    return sorted(S)

def ab_opts(sizes):
    opts = {(0, 0)}
    for s in sizes:
        opts = opts | {(a + s, b) for a, b in opts} | {(a, b + s) for a, b in opts}
    return sorted(opts)

def coset_orbits(g, M, Pel):
    cl, orb, cos = classes(g, M, Pel)
    corep = cos.copy()
    for t in M:
        corep = np.minimum(corep, cos[g.index(g.X * t)])
    o = {}
    for c, r in zip(cos.tolist(), corep.tolist()):
        o.setdefault(r, set()).add(c)
    return [(len(cs), cl[r]) for r, cs in o.items()]

def l1(orbs, At, Bt, target):
    INF = 10 ** 9
    lo = np.full((At + 1, Bt + 1), INF, dtype=np.int64); hi = np.full((At + 1, Bt + 1), -INF, dtype=np.int64)
    lo[0, 0] = hi[0, 0] = 0
    for o, sizes in orbs:
        nlo = np.full_like(lo, INF); nhi = np.full_like(hi, -INF)
        for a, b in ab_opts(sizes):
            da, db, ds = o * a, o * b, o * (a - b) ** 2
            if da > At or db > Bt: continue
            sl = lo[:At + 1 - da, :Bt + 1 - db]; sh = hi[:At + 1 - da, :Bt + 1 - db]
            ok = sl < INF
            tl = nlo[da:, db:]; th = nhi[da:, db:]
            np.minimum(tl, np.where(ok, sl + ds, INF), out=tl)
            np.maximum(th, np.where(ok, sh + ds, -INF), out=th)
        lo, hi = nlo, nhi
    return int(lo[At, Bt]), int(hi[At, Bt])

def l2(orbs, At, Bt, target, cap=3 * 10 ** 8):
    if (At + 1) * (Bt + 1) * (target + 1) > cap: return None
    R = np.zeros((At + 1, Bt + 1, target + 1), dtype=bool); R[0, 0, 0] = True
    for o, sizes in orbs:
        N = np.zeros_like(R)
        for a, b in ab_opts(sizes):
            da, db, ds = o * a, o * b, o * (a - b) ** 2
            if da > At or db > Bt or ds > target: continue
            N[da:, db:, ds:] |= R[:At + 1 - da, :Bt + 1 - db, :target + 1 - ds]
        R = N
    return bool(R[At, Bt, target])

def row_test(v, k, lam, ds, orders, source="G", exact=False, p=None):
    n = k - lam; s2 = k + lam * (v - 1); s = math.isqrt(s2)
    if s * s != s2: return "C1"
    g = G(ds)
    if source == "G":
        if math.gcd(v, abs(n)) != 1: return None
        M = mults(g.e, n)
    else:
        M = mults_R(g.e, v, n, p)
        if M is None or math.gcd(s, v // p) != 1: return None
    At, Bt, target = (k + s) // 2, (k - s) // 2, None
    res = []
    for gi, Pel in g.cyclic_subgroups(orders):
        m = len(Pel); target = n + m * lam
        orbs = coset_orbits(g, M, Pel)
        lo, hi = l1(orbs, At, Bt, target)
        kill1 = not (lo <= target <= hi)
        ex = None
        if exact and not kill1: ex = l2(orbs, At, Bt, target)
        res.append((m, g.X[gi].tolist(), len(M), lo, hi, target, kill1, ex))
    return res
