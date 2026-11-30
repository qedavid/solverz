# one quotient kill with rlib: kill1.py t m q1,q2,...
import sys, time
from rlib import *
t, m = int(sys.argv[1]), int(sys.argv[2]); mods = [int(x) for x in sys.argv[3].split(",")]
P = [x for x in family(t) if x["m"] == m][0]
t0 = time.time()
print(f"t={t} (v,k,lam)=({P['v']},{P['k']},{P['lam']}) w={factorize(P['w'])} on {mods}", flush=True)
G, Ws, Xs, sols = pairs_on(P, mods)
print(f"      -> {len(sols)} pairs  [{time.time()-t0:.1f}s]", flush=True)
