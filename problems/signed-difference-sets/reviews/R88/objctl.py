"""Refuter R4Q positive control: on stored sets with gcd(v,n)=1, the fixed translate is M-invariant, and the own
L1/L2 DP over every prime-order P accepts the true configuration (target inside [lo,hi] and exactly reachable)."""
import sys, os, re, math, glob
import numpy as np
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from dp import *
stats = dict(files=0, used=0, lines=0, viol=0, notfixed=0, exact_ok=0, exact_skip=0)
for f in sorted(glob.glob(WT + "/objects/O*.txt")):
    L = open(f, encoding="utf-8").read().split("\n")
    m = re.match(r"\s*((?:C\d+x?)+)\s*\((\d+),(\d+),(-?\d+)\)", L[0])
    if not m: continue
    stats["files"] += 1
    ds = [int(x) for x in re.findall(r"C(\d+)", m[1])]; v, k, lam = int(m[2]), int(m[3]), int(m[4]); n = k - lam
    if n == 0 or math.gcd(v, abs(n)) != 1 or v > 600: continue
    g = G(ds); M = mults(g.e, n)
    if len(M) <= 1: continue
    D = np.zeros(g.v, dtype=np.int64)
    for ln in L[1:]:
        t = ln.split()
        if t: D[g.index(np.array([int(x) for x in t[:-1]]))] = 1 if t[-1] == "+" else -1
    if D.sum() < 0: D = -D
    fixed = None
    for a in range(g.v):
        Da = D[g.index(g.X + g.X[a])]
        if all((Da[g.index(g.X * t)] == Da).all() for t in M): fixed = Da; break
    if fixed is None: stats["notfixed"] += 1; print("NOT FIXED", f); continue
    stats["used"] += 1; s = int(fixed.sum())
    for gi, Pel in g.cyclic_subgroups(set(primes_of(v))):
        mm = len(Pel); target = n + mm * lam
        cl, orb, cos = classes(g, M, Pel)
        # constant on classes
        key = {}
        for x in range(g.v):
            kk = (int(cos[x]), int(orb[x]))
            if key.setdefault(kk, fixed[x]) != fixed[x]: stats["viol"] += 1; print("class viol", f)
        sig = {}
        for x in range(g.v): sig[int(cos[x])] = sig.get(int(cos[x]), 0) + int(fixed[x])
        if sum(z * z for z in sig.values()) != target: stats["viol"] += 1; print("Q1 viol", f)
        orbs = coset_orbits(g, M, Pel)
        lo, hi = l1(orbs, (k + s) // 2, (k - s) // 2, target)
        stats["lines"] += 1
        if not (lo <= target <= hi): stats["viol"] += 1; print("L1 viol", f, gi)
        ex = l2(orbs, (k + s) // 2, (k - s) // 2, target, cap=10 ** 8)
        if ex is None: stats["exact_skip"] += 1
        elif ex: stats["exact_ok"] += 1
        else: stats["viol"] += 1; print("L2 viol", f, gi)
print(stats)
