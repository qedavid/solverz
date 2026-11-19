"""N20961 = SDS(280,252,216) in Z280; C38 data derived here from (v,k,lam) alone, then searched."""
import math, sys
from h6search import search
v, k, lam = 280, 252, 216
n = k - lam
s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
p, r, ks = 2, 2, [5]
H = r * p * math.prod(ks); c = v // H; assert v % H == 0
fib = p * c
QW = k + lam * (fib - 1); tW = lam * fib
assert QW % p**2 == 0 and tW % p**2 == 0 and s % p == 0
Q, t, s1 = QW // p**2, tW // p**2, s // p
amax = k // p
print("n", n, "s", s, "c", c, "Q", Q, "t", t, "s'", s1, "amax", amax, "Q-t", Q - t)
for M in (3, 1):
    cnt, nodes, found = search([r] + ks, c, Q, t, s1, amax, M)
    print("M", M, "vectors", cnt, "nodes", nodes, found)
# positive control: raise c to 15, the hand proof predicts Z = 12 + 3 delta_g (10 positions) and negatives: 20
for M in (3, 1):
    cnt, nodes, found = search([r] + ks, 15, Q, t, s1, amax, M)
    print("c=15 M", M, "vectors", cnt, "nodes", nodes, found[:2])
# same on Z10 as a cyclic group (isomorphic: Z2 x Z5 = Z10)
cnt, nodes, found = search([10], 15, Q, t, s1, amax, 3)
print("Z10 c=15 M 3", cnt, nodes)
