"""Refuter R4Q positive control for own Q2: on stored sets (gcd(v,n)=1, |M|>1), the fixed translate's true Z is listed
and survives the block count on every (P, phi) line."""
import sys, re, math, glob
import numpy as np
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from q2 import *
list_Z.__defaults__ = (2 * 10 ** 6,)
st = dict(sets=0, lines=0, viol=0, cap=0)
for f in sorted(glob.glob(WT + "/objects/O*.txt")):
    L = open(f, encoding="utf-8").read().split("\n")
    m = re.match(r"\s*((?:C\d+x?)+)\s*\((\d+),(\d+),(-?\d+)\)", L[0])
    if not m: continue
    ds = [int(x) for x in re.findall(r"C(\d+)", m[1])]; v, k, lam = int(m[2]), int(m[3]), int(m[4]); n = k - lam
    if n == 0 or math.gcd(v, abs(n)) != 1 or v > 600: continue
    g = G(ds); M = mults(g.e, n)
    if len(M) <= 1: continue
    D = np.zeros(g.v, dtype=np.int64)
    for ln in L[1:]:
        t = ln.split()
        if t: D[g.index(np.array([int(x) for x in t[:-1]]))] = 1 if t[-1] == "+" else -1
    if D.sum() < 0: D = -D
    for a in range(g.v):
        Da = D[g.index(g.X + g.X[a])]
        if all((Da[g.index(g.X * t)] == Da).all() for t in M): break
    s = int(Da.sum()); st["sets"] += 1
    for q in primes_of(v):
        for r in primes_of(v):
            nl = 0
            for gi, Pel in g.cyclic_subgroups({q}):
                for phi in homs(ds, r):
                    if nl >= 12: break
                    blk = (g.X @ np.array(phi)) % r
                    if any(blk[p] != 0 for p in Pel): continue
                    Z = [int(Da[blk == j].sum()) for j in range(r)]
                    try:
                        res = q2_line(g, M, Pel, phi, r, v, k, lam, s, n)
                    except RuntimeError:
                        st["cap"] += 1; continue
                    st["lines"] += 1; nl += 1
                    if Z not in res[2]: st["viol"] += 1; print("VIOL", f, q, r, phi, Z)
    print(f, st, flush=True)
print(st)
