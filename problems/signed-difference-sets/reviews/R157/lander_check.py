"""R157: (4606,3070,2046) in Z2 x Z7^2 x Z47: orbits of y -> 2y on Z7 x Z47, the bounded check (entries in [0,14])
and the count of orbit-constant integer vectors with sum 3070 and square sum 29668 (no bound; and nonnegative only)."""
from collections import Counter, defaultdict
v, k, lam = 4606, 3070, 2046
n = k - lam
assert k * (k - 1) == lam * (v - 1)
K = v // (7 * 47)
S1, S2 = k, n + K * lam
print("n", n, "kernel", K, "targets", S1, S2)
seen, sizes = set(), []
for a in range(7):
    for b in range(47):
        if (a, b) in seen: continue
        o, x = 0, (a, b)
        while x not in seen:
            seen.add(x); o += 1; x = (2 * x[0] % 7, 2 * x[1] % 47)
        sizes.append(o)
print("orbit sizes", sorted(sizes, reverse=True), "count", len(sizes))

def count(lo, hi):
    states = Counter({(0, 0): 1})
    order = sorted(sizes, reverse=True)
    for i, s in enumerate(order):
        rest = sum(order[i + 1:])
        nxt = Counter()
        for (a, b), c in states.items():
            for x in range(lo, hi + 1):
                a2, b2 = a + s * x, b + s * x * x
                if b2 > S2: continue
                # the rest must close the gap: |S1 - a2| <= sqrt(rest * (S2 - b2)) (Cauchy-Schwarz)
                if (S1 - a2) ** 2 > rest * (S2 - b2): continue
                nxt[(a2, b2)] += c
        states = nxt
    return states.get((S1, S2), 0)

print("bounded [0,14]:", count(0, K))
import math
m = math.isqrt(S2)
print("nonnegative, no upper bound:", count(0, m))
print("any sign, no bound:", count(-m, m))
