"""O4: exhaustive check of H2 inside G[2] (see h2_check.py for the setup), organised by zero counts.
Step 1: all distributions (z0; multiset z_1..z_15 >= 0) with sum 10 and the summed identity
        C(z0,2) + sum_i [C(z_i,2) + 2 z_i] = 45 (sum over the 15 involutions of 3).
Step 2: for each distribution, exhaustive search over the actual offset subsets (C0 up to translation)."""
import itertools, math, numpy as np
from functools import lru_cache
def parts(n, maxp, k):
    if n == 0: yield (); return
    if k == 0: return
    for p in range(min(n, maxp), 0, -1):
        for rest in parts(n - p, p, k - 1): yield (p,) + rest
dists = []
for z0 in range(0, 11):
    for P in parts(10 - z0, 10, 15):
        if math.comb(z0, 2) + sum(math.comb(z, 2) + 2 * z for z in P) == 45: dists.append((z0, P))
print("distributions meeting the summed identity:", dists)
def contrib(S, minus):
    c = [0] * 16
    for x, y in itertools.combinations(S, 2): c[x ^ y] += 1
    if minus:
        for x in S: c[x] += 2
    return np.array(c[1:])
sols = []
for z0, P in dists:
    C0 = []
    for S in itertools.combinations(range(16), z0):
        if S and S[0] != 0: continue          # translate C0 so it contains offset 0 (if non-empty)
        c = contrib(S, False)
        if c.max() <= 3: C0.append((S, c))
    byz = {z: [(S, c) for S in itertools.combinations(range(1, 16), z) for c in [contrib(S, True)] if c.max() <= 3] for z in set(P)}
    target = np.full(15, 3)
    def rec(i, rem, chosen):
        if i == len(P):
            if not rem.any(): sols.append((z0, P, list(chosen)))
            return
        for S, c in byz[P[i]]:
            if (c <= rem).all():
                chosen.append(S); rec(i + 1, rem - c, chosen); chosen.pop()
    for S0, c0 in C0:
        if (c0 <= target).all(): rec(0, target - c0, [S0])
    print("distribution", (z0, P), "C0 candidates", len(C0), "solutions so far", len(sols), flush=True)
print("total solutions:", len(sols))
from collections import Counter
print(Counter((z0, P) for z0, P, _ in sols))
