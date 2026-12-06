"""Decode the two Lean-only sets of lean/SignedDifferenceSets/R88Sets.lean (bit i = element (i//49, i//7 % 7, i % 7);
any coordinate order is an automorphism of Z7^3, so the check does not depend on it) and check them from scratch."""
import re, itertools, collections
t = open('lean/SignedDifferenceSets/R88Sets.lean', encoding='utf-8').read()
for name, (k, lam) in (('N31751', (99, 1)), ('N31757', (100, 2))):
    blk = t.split('namespace SignedDifferenceSets.SetRows.' + name)[1]
    plus = int(re.search(r'def plus : ℕ := (0x[0-9a-f]+)', blk).group(1), 16)
    minus = int(re.search(r'def minus : ℕ := (0x[0-9a-f]+)', blk).group(1), 16)
    assert plus & minus == 0
    D = {}
    for i in range(343):
        x = (i // 49, i // 7 % 7, i % 7)
        if plus >> i & 1: D[x] = 1
        if minus >> i & 1: D[x] = -1
    ac = collections.Counter()
    for (x, a), (y, b) in itertools.product(D.items(), repeat=2):
        ac[tuple((p - q) % 7 for p, q in zip(x, y))] += a * b
    ok = len(D) == k and ac[(0, 0, 0)] == k and all(ac[g] == lam for g in itertools.product(range(7), repeat=3) if g != (0, 0, 0))
    print(name, 'k', len(D), 'plus', sum(v == 1 for v in D.values()), 'SDS(343,%d,%d):' % (k, lam), ok)
