"""rigid_orbits.py restricted to the cyclic groups where gcd(v, M(m)) = 1 (m = 5..mmax, v <= vmax)."""
import math, sys
from brute import m_ok, pf
from rigid_orbits import nontrivial
vmax, mmax = int(sys.argv[1]), int(sys.argv[2])
for m in ([int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else range(5, mmax + 1)):
    vs = [v for v in range(2, vmax + 1) if math.gcd(v, m) == 1 and m_ok(m, set(pf(v)))]
    viol = 0; feas = 0
    for v in vs:
        cnt, found = nontrivial(v, m); feas += cnt
        if found: viol += 1; print("VIOLATION", v, m, found[:2], flush=True)
    print(f"m={m}: {len(vs)} cyclic groups v<={vmax} with gcd(v,M(m))=1; knapsack-feasible X {feas}; violations {viol}", flush=True)
