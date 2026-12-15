# Validation of rlib: it must find known objects fixed by the multiplier 2 and reject broken ones.
import itertools, math
import numpy as np
from rlib import *

def check(name, mods, n, mu, total, lo, hi, expect_min=1, expect_exact=None):
    G = Gamma(mods)
    sols, nc = all_invariant(G, n, mu, total, lo, hi)
    for f in sols:                      # re-verify every winner by brute-force convolution on the whole group
        ac = G.autocorr_brute(f)
        assert ac[0] == n + mu and np.all(ac[1:] == mu), name
    ok = (len(sols) >= expect_min) if expect_exact is None else (len(sols) == expect_exact)
    print(f"{name}: candidates={nc} solutions={len(sols)} -> {'OK' if ok else 'FAIL'}")
    return sols

# Singer and other difference sets with multiplier 2 (n a power of 2): (v,k,lam)
for (v, k, lam) in [(7, 3, 1), (15, 7, 3), (21, 5, 1), (31, 15, 7), (73, 9, 1), (63, 31, 15), (85, 21, 5), (273, 17, 1), (127, 63, 31)]:
    check(f"DS({v},{k},{lam}) in Z_{v}", [v], k - lam, lam, k, 0, 1)
# known-count check by brute force over all 2-invariant 0/1 functions (independent of enum_lin_quad)
for (v, k, lam) in [(7, 3, 1), (15, 7, 3), (21, 5, 1), (31, 15, 7), (63, 31, 15), (73, 9, 1)]:
    G = Gamma([v]); r = len(G.sizes)
    cnt = 0
    for bits in itertools.product((0, 1), repeat=r):
        if sum(b * s for b, s in zip(bits, G.sizes)) != k: continue
        ac = G.autocorr_brute(bits)
        if ac[0] == k and np.all(ac[1:] == lam): cnt += 1
    sols, _ = all_invariant(G, k - lam, lam, k, 0, 1)
    print(f"   brute force count in Z_{v}: {cnt}; all_invariant: {len(sols)} -> {'OK' if cnt == len(sols) else 'FAIL'}")
# circulant weighing matrices fixed by 2: CW(7,4), CW(21,16), CW(31,16); entries 0, +-1
for (v, wt) in [(7, 4), (21, 16), (31, 16), (63, 16)]:
    check(f"CW({v},{wt})", [v], wt, 0, math.isqrt(wt), -1, 1)
# broken instances must give nothing
G = Gamma([15])
z = enum_lin_quad(sorted(G.sizes, reverse=True), 7, 7, 0, 1)
bad = [f for f in z if all(int(a) == 2 for a in G.autocorr(f)[1:])]
print(f"reject: 0/1 functions on Z_15 of weight 7 with autocorrelation 2 (should be none): {len(bad)} -> {'OK' if not bad else 'FAIL'}")
check("reject: CW(15,16) impossible weight", [15], 16, 0, 4, -1, 1, expect_exact=0)
# structure constants against brute force on a non-cyclic group
G = Gamma([3, 3, 7])
rng = np.random.default_rng(1)
for _ in range(20):
    f = rng.integers(-3, 4, size=len(G.sizes))
    ac = G.autocorr(f); br = G.autocorr_brute(f)
    assert all(int(ac[i]) == int(br[G.reps[i]]) for i in range(len(G.reps)))
    assert all(int(br[x]) == int(ac[G.orb[x]]) for x in range(G.N))
print("structure constants = brute force on Z_3 x Z_3 x Z_7 (20 random functions): OK")
