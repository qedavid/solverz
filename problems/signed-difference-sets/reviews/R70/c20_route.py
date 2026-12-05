"""Route B (I25's view, no Ma, no residue): every integer Y on C20 (fibres 14) with C3's demands:
|Y| <= 14, sum Y^2 = 3060, autocorrelation 3024 at every shift, sum Y = +-246, sum|Y| <= 252. Own search (h6search)."""
import sys, time
from h6search import search
k, lam, v = 252, 216, 280
c = 14
Q, t, s = k + lam * (c - 1), lam * c, 246
assert s * s == k + lam * (v - 1)
cap = int(sys.argv[1]) if len(sys.argv) > 1 else 5 * 10**7
t0 = time.time()
try:
    cnt, nodes, found = search([20], c, Q, t, s, k, 1, cap=cap, keep=3)
    print("C20 vectors", cnt, "nodes", nodes, found, "time", round(time.time() - t0, 1), flush=True)
except RuntimeError:
    print("C20 CAP at", cap, "time", round(time.time() - t0, 1), flush=True)
