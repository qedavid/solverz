"""Numerical check of the parity lemma's intermediate claims (notes lines 128-138)."""
import math
from pellenum import sols
# e^k = a_k + c_k * 2 sqrt 2, k in [-60, 60]
def epow(k):
    a, c = 1, 0
    for _ in range(abs(k)):
        a, c = (3 * a + 8 * c, a + 3 * c) if k > 0 else (3 * a - 8 * c, -a + 3 * c)
    return a, c
for k in range(-60, 61):
    a, c = epow(k)
    assert a * a - 8 * c * c == 1 and a % 2 == 1 and c % 2 == k % 2 and (k % 2 or c % 3 == 0)
# every solution of t^2 - 8 w^2 = 49 (w < 10^200) lies on one of the three orbits, and the divisibility follows
W = 10**200
n = {"7": 0, "11+6r2": 0}; bad = 0
for w in sols(8, 49, (3, 1), W):
    t = math.isqrt(49 + 8 * w * w)
    if t % 7 == 0 and w % 7 == 0: n["7"] += 1
    else: n["11+6r2"] += 1
    if w % 2 == 1 and not (w % 3 == 0 or w % 7 == 0): bad += 1
    if w % 2 == 1 and w % 7 != 0 and w % 3 != 0: bad += 1
print("L2 solutions by branch", n, "odd w without 3|w or 7|w:", bad)
oddw = [w for w in sols(8, 49, (3, 1), W) if w % 2]
print("odd-w L2 solutions:", len(oddw), " of which 3|w:", sum(w % 3 == 0 for w in oddw), " 7|w:", sum(w % 7 == 0 for w in oddw))
ev = [w for w in sols(8, 1, (3, 1), W) if w % 2 == 0]
print("even-w L1 solutions:", len(ev), "all 3|w:", all(w % 3 == 0 for w in ev))
