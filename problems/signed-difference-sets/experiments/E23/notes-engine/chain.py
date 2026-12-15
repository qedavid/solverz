# chain.py t mp mm spec1 spec2 ... : full.solve_chain with the node/candidate limits of auto.py (memory-safe).
import sys, time
import auto, full
from survey import params
import os
CAND_CAP = int(os.environ.get("CAND_CAP", "400000"))
auto.NODE_LIMIT = int(float(sys.argv[1])); args = sys.argv[2:]
t, mp, mm = int(args[0]), int(args[1]), int(args[2])
P = [p for p in params(t) if p['mp'] == mp and p['mm'] == mm][0]
chain = [tuple(int(x) for x in s.split(",")) for s in args[3:]]
print(f"(v,k,lam)=({P['v']},{P['k']},{P['lam']}) w0={P['w0']} w1={P['w1']} chain={chain} node limit {auto.NODE_LIMIT}", flush=True)
t0 = time.time()
try:
    # cap on stored candidates: 400k (memory)
    orig = full.solve_level
    full.solve_level = lambda P, G, coarse=None, verbose=True, cap=400_000: orig(P, G, coarse, verbose, CAND_CAP)
    res = full.solve_chain(P, chain)
    print("   result:", "CAPPED" if res is None else f"{len(res)} solutions", f"({time.time()-t0:.1f}s)", flush=True)
except auto.Capped:
    print(f"   result: CAPPED by node/candidate limit ({time.time()-t0:.1f}s)", flush=True)
