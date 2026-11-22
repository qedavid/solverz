# Negative control for the referee solver: the rows of stored sets (n square, gcd(v, n) = 1) must never be killed.
import sys, os, glob, math, time
sys.path.insert(0, os.path.dirname(__file__))
import xsolve
from objcheck import load
for fn in sorted(glob.glob(os.path.join(os.path.dirname(__file__), "../../../objects/O*.txt"))):
    grp, v, k, lam, D = load(fn)
    n = k - lam; m = math.isqrt(n)
    if n < 4 or m * m != n or math.gcd(v, n) != 1 or v > 500: continue
    t0 = time.time()
    res, log = xsolve.test_row(grp, k, lam)
    print(os.path.basename(fn), grp, (v, k, lam), res, [(l[0], l[1], l[-1]) for l in log], "%.1fs" % (time.time() - t0), flush=True)
