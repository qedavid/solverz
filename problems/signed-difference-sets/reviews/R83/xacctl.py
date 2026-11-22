# Negative control for xac.py: on rows of stored sets every t must leave a feasible choice whose vector passes the exact check.
import sys, os, glob, math
sys.path.insert(0, os.path.dirname(__file__))
from xac import check
from objcheck import load
from xcore import *
bad = 0; tested = 0
for fn in sorted(glob.glob(os.path.join(os.path.dirname(__file__), "../../../objects/O*.txt"))):
    grp, v, k, lam, D = load(fn)
    n = k - lam; m = math.isqrt(n)
    if n < 4 or m * m != n or math.gcd(v, n) != 1 or v > 500: continue
    Gr = Grp(grp); e, M = mult_group(grp, m)
    ds = [d for d in range(2, e + 1) if e % d == 0 and all(self_conj(p, d) for p in primes(m))]
    if len(M) <= 1 or not ds: continue
    for t in M:
        if t == 1: continue
        F = [x for x in Gr.G if Gr.mul(t, x) == x]
        if len(F) == v or len(F) > 64: continue
        vs, nF, N, gG = check(grp, k, lam, t, time_limit=120)
        ok = any(not isinstance(x, str) and x[1] for x in vs)
        tested += 1; bad += (not ok)
        print(os.path.basename(fn), grp, (v, k, lam), "t", t, "|F|", nF, "gG", gG, "feasible+verified" if ok else "NOT FOUND", [x if isinstance(x, str) else x[0] for x in vs], flush=True)
print("tested", tested, "bad", bad)
