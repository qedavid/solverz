# Negative control for xdfs.py and xbrute.py on rows of stored sets: every t must leave a solution.
import sys, os, glob, math
sys.path.insert(0, os.path.dirname(__file__))
from xdfs import run
from xbrute import brute
from objcheck import load
from xcore import *
bad = 0; tested = 0; tb = 0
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
        res, N, nodes = run(grp, k, lam, t, nodecap=10**6)
        okd = "feasible" in res
        sv, N2 = brute(grp, k, lam, t)
        okb = sv is None or sv > 0
        tested += 1; tb += sv is not None; bad += (not okd) + (not okb)
        if not (okd and okb): print("FAIL", fn, t, res, sv)
print("tested", tested, "brute-tested", tb, "failures", bad)
