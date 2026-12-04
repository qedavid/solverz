# Independent re-derivation of the quotient kills of scratch/lander/notes.md with rlib (exact, no FFT, no chain).
import sys, time
from rlib import *

def P_of(t, m):
    return [P for P in family(t) if P["m"] == m][0]

JOBS = [
    (2, 15, [35], "control: (70,46,30) on Z_35, expected 0"),
    (4, 5, [47], "(7050,266,10) on Z_47, expected 0"),
    (4, 15, [151], "(2718,286,30) on Z_151, notes: 10 pairs"),
    (4, 15, [3], "(2718,286,30) on Z_3"),
    (5, 1023, [329], "(4606,3070,2046) on Z_329 (direct), expected 0"),
    (5, 1023, [7, 47], "(4606,3070,2046) on Z_7 x Z_47 (same group, other coordinates)"),
    (5, 341, [237], "(4266,1706,682) on Z_237, expected 0"),
    (5, 33, [391], "(17986,1090,66) on Z_391, expected 0"),
    (5, 1, [161], "(525826,1026,2) on Z_161, notes: 21 W, 4 pairs"),
    (5, 1, [1633], "(525826,1026,2) on Z_1633, expected 0"),
]
for (t, m, mods, what) in JOBS:
    P = P_of(t, m)
    t0 = time.time()
    print(f"{what}: (v,k,lam)=({P['v']},{P['k']},{P['lam']}) w={P['w']}={factorize(P['w'])}", flush=True)
    G, Ws, Xs, sols = pairs_on(P, mods)
    print(f"      -> {len(sols)} pairs  [{time.time()-t0:.1f}s]", flush=True)
