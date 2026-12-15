"""Exhaustive: all integer a on Z_21 = Z_7 x Z_3 with sum a^2 = 9, sum a = 7, autocorrelation 2 at every shift != 0
(i.e. a a* = 7 + 2G, 7 || n).  Then test the slice lemma S on each.  Patterns: eight +1 and one -1 (an SDS (21,9,2));
one +2 and five +1."""
import itertools
from rows import *
v = 21
def ac(a):
    return [sum(a[x] * a[(x + g) % v] for x in range(v)) for g in range(v)]
sols = []
# pattern A: -1 at 0 (translation), eight +1 elsewhere
for S in itertools.combinations(range(1, v), 8):
    a = [0] * v; a[0] = -1
    for x in S: a[x] = 1
    c = ac(a)
    if all(c[g] == 2 for g in range(1, v)): sols.append(('A', a))
# pattern B: +2 at 0, five +1 elsewhere
for S in itertools.combinations(range(1, v), 5):
    a = [0] * v; a[0] = 2
    for x in S: a[x] = 1
    c = ac(a)
    if all(c[g] == 2 for g in range(1, v)): sols.append(('B', a))
print('solutions', len(sols))
p, q = 7, 3
u = pow(q, -1, p)
def sl(a, j):   # slice j in Z_7: y in Z_3 -> a(x) with x = j mod 7, y mod 3
    return [a[next(x for x in range(v) if x % 7 == j and x % 3 == y)] for y in range(q)]
bad = 0
for pat, a in sols:
    D = [sl(a, j) for j in range(p)]; z = [sum(d) for d in D]
    for i in range(p):
        for j in range(p):
            for g in range(q):
                c = sum(D[i][(y + g) % q] * D[j][y] for y in range(q))
                if (c - u * z[i] * z[j]) % p: bad += 1
print('S violations', bad)
for s in sols[:4]: print(s)
