"""N341 by a root-first brute force independent of the E logic and of engine.roots: all Y on C3 x C2 x C4 (c = 2)
with C3, F1 (mod 3), box and (M), s = 18."""
import lowprio, time
import engine as eng
from validate_regime2 import brute

P = eng.setup(48, 42, 6, 3, 1, (2, 4), 1)
t0 = time.time()
print("N341 brute (zeta by full enumeration of [-2,2]^8, all columns): Y exists =", brute(P), "sec", round(time.time() - t0), flush=True)
