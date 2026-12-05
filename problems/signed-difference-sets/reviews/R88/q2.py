"""Refuter R4Q: own two-level count (Rule Q2). Z on Z_r = G/G1 (C3, M-invariant), then per Z a block-wise min/max DP."""
import sys, math, itertools
import numpy as np
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from grp import *
from dp import mults_R, ab_opts

INF = 10 ** 9

def list_Z(r, Mr, s, v, k, lam, n, cap=3 * 10 ** 7):
    orbs, seen = [], set()
    for j in range(r):
        if j in seen: continue
        o = sorted({(t * j) % r for t in Mr}); seen |= set(o); orbs.append(o)
    orbs.sort(key=lambda o: -len(o))
    sq = n + (v // r) * lam; bound = v // r; out = []; nodes = [0]
    def corr_ok(Z):
        for j in range(1, r):
            if sum(Z[i] * Z[(i + j) % r] for i in range(r)) != (v // r) * lam: return False
        return True
    def dfs(i, vals, rs, rq):
        nodes[0] += 1
        if nodes[0] > cap: raise RuntimeError("cap")
        rest = sum(len(o) for o in orbs[i:])
        if rest == 0:
            if rs == 0 and rq == 0:
                Z = [0] * r
                for o, u in zip(orbs, vals):
                    for j in o: Z[j] = u
                if corr_ok(Z): out.append(Z)
            return
        if rs * rs > rest * rq: return
        L = len(orbs[i])
        if i == len(orbs) - 1:
            if rs % L == 0 and L * (rs // L) ** 2 == rq and abs(rs // L) <= bound: dfs(i + 1, vals + [rs // L], 0, 0)
            return
        ub = min(bound, math.isqrt(rq // L))
        for u in range(-ub, ub + 1):
            dfs(i + 1, vals + [u], rs - L * u, rq - L * u * u)
    dfs(0, [], s, sq)
    return out

def homs(ds, r):
    """Surjective homs G -> Z_r up to unit scaling: coefficient vectors."""
    idx = [i for i, d in enumerate(ds) if d % r == 0]
    res = []
    for c in itertools.product(range(r), repeat=len(idx)):
        if all(x == 0 for x in c): continue
        first = next(x for x in c if x)
        if first != 1: continue
        cv = [0] * len(ds)
        for i, x in zip(idx, c): cv[i] = x
        res.append(cv)
    return res

def q2_line(g, M, Pel, phi, r, v, k, lam, s, n):
    m = len(Pel); target = n + m * lam; At = (k + s) // 2
    blk = (g.X @ np.array(phi)) % r
    if any(blk[p] != 0 for p in Pel): return None
    _, orb, cos = classes(g, M, Pel)
    Mr = sorted({t % r for t in M})
    Zs = list_Z(r, Mr, s, v, k, lam, n)
    # coset classes and coset orbits
    corep = cos.copy()
    for t in M: corep = np.minimum(corep, cos[g.index(g.X * t)])
    cl = {}
    for c, o in zip(cos.tolist(), orb.tolist()):
        cl.setdefault(c, {}).setdefault(o, 0); cl[c][o] += 1
    # block orbits
    bo, seen = [], set()
    for j in range(r):
        if j in seen: continue
        o = sorted({(t * j) % r for t in Mr}); seen |= set(o); bo.append(o)
    # for block representative j: coset orbits meeting block j and their count inside block j
    cos_blk = {c: int(blk[c]) for c in set(cos.tolist())}
    per_block = {}
    for o in bo:
        j = o[0]; cnt = {}
        for c in cos_blk:
            if cos_blk[c] == j:
                rep = int(corep[c]); cnt.setdefault(rep, [0, sorted(cl[c].values())]); cnt[rep][0] += 1
        per_block[j] = (len(o), list(cnt.values()))
    blocksize = v // r
    live = []
    for Z in Zs:
        # 1-D DP over block orbits on A_total
        tot_lo = {0: 0}; tot_hi = {0: 0}
        for j, (mult, pieces) in per_block.items():
            Bmax = blocksize
            lo = np.full((blocksize + 1, blocksize + 1), INF, dtype=np.int64); hi = np.full_like(lo, -INF)
            lo[0, 0] = hi[0, 0] = 0
            for c, sizes in pieces:
                nlo = np.full_like(lo, INF); nhi = np.full_like(hi, -INF)
                for a, b in ab_opts(sizes):
                    da, db, dsq = c * a, c * b, c * (a - b) ** 2
                    sl = lo[:blocksize + 1 - da, :blocksize + 1 - db]; sh = hi[:blocksize + 1 - da, :blocksize + 1 - db]
                    ok = sl < INF
                    tl = nlo[da:, db:]; th = nhi[da:, db:]
                    np.minimum(tl, np.where(ok, sl + dsq, INF), out=tl)
                    np.maximum(th, np.where(ok, sh + dsq, -INF), out=th)
                lo, hi = nlo, nhi
            tab = {}
            for A in range(blocksize + 1):
                B = A - Z[j]
                if 0 <= B <= blocksize and lo[A, B] < INF: tab[A] = (int(lo[A, B]), int(hi[A, B]))
            nl, nh = {}, {}
            for T in tot_lo:
                for A, (l, h) in tab.items():
                    T2 = T + mult * A
                    if T2 > At: continue
                    nl[T2] = min(nl.get(T2, INF), tot_lo[T] + mult * l); nh[T2] = max(nh.get(T2, -INF), tot_hi[T] + mult * h)
            tot_lo, tot_hi = nl, nh
        if At in tot_lo and tot_lo[At] <= target <= tot_hi[At]: live.append(Z)
    return len(Zs), len(live), live

def q2_row(v, k, lam, ds, Porder, r, source="G", p=None):
    n = k - lam; s = math.isqrt(k + lam * (v - 1)); g = G(ds)
    M = mults(g.e, n) if source == "G" else mults_R(g.e, v, n, p)
    out = []
    for gi, Pel in g.cyclic_subgroups({Porder}):
        for phi in homs(ds, r):
            try:
                res = q2_line(g, M, Pel, phi, r, v, k, lam, s, n)
            except RuntimeError:
                out.append((g.X[gi].tolist(), phi, "cap")); continue
            if res is None: continue
            out.append((g.X[gi].tolist(), phi, res))
            if res[1] == 0: return True, out
    return False, out
