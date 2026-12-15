"""Refuter R4Q: every SDS on Z_9 (all 3^9 sign patterns); where gcd(9, n) = 1 and M holds t = 1 mod 3, t != 1 mod 9,
some translate must be M-fixed and constant on the cosets 1 + P, 2 + P (P = {0,3,6}); L0 must hold."""
import itertools, math, sys
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from grp import mults
cnt = {}; bad = 0; tested = 0
for D in itertools.product((-1, 0, 1), repeat=9):
    k = sum(1 for d in D if d)
    if k == 0: continue
    ac = [sum(D[x] * D[(x + g) % 9] for x in range(9)) for g in range(9)]
    if len(set(ac[1:])) != 1: continue
    lam = ac[1]; n = k - lam
    if n == 0: continue
    cnt[(k, lam)] = cnt.get((k, lam), 0) + 1
    if math.gcd(9, n) != 1: continue
    M = mults(9, n)
    if not any(t % 3 == 1 and t != 1 for t in M): continue
    tested += 1
    ok = False
    for a in range(9):
        Da = [D[(x + a) % 9] for x in range(9)]
        if all(Da[(t * x) % 9] == Da[x] for t in M for x in range(9)):
            ok = all(len({Da[c], Da[c + 3], Da[c + 6]}) == 1 for c in (1, 2))
            # L0 (closed form): (q-1) n <= (v/q^2)(q^2-1) = 8
            ok = ok and 2 * n <= 8
            break
    bad += not ok
print("SDS counts (k, lam):", cnt); print("tested", tested, "violations", bad)
