"""validate rlib.counts_feasible against brute force (all multisets) on small random cases; witnesses checked exactly"""
import random, itertools
from rlib import counts_feasible
random.seed(1); bad = 0; tot = 0
for _ in range(3000):
    c = random.randint(1, 4); h = random.randint(1, 6)
    vals = sorted(random.sample(range(-c, c + 1), random.randint(1, 2 * c + 1)))
    S1 = random.randint(-h * c, h * c); S2 = random.randint(0, h * c * c)
    if random.random() < 0.5:                       # make many feasible: take a random multiset
        ms = [random.choice(vals) for _ in range(h)]; S1 = sum(ms); S2 = sum(x * x for x in ms)
    bf = any(sum(t) == S1 and sum(x * x for x in t) == S2 for t in itertools.combinations_with_replacement(vals, h))
    ok, wit = counts_feasible(vals, h, S1, S2, want_witness=True)
    tot += 1
    if ok != bf: bad += 1; print('MISMATCH', vals, h, S1, S2, ok, bf)
    if ok:
        assert sum(wit.values()) == h and sum(w * q for w, q in wit.items()) == S1 and sum(w * w * q for w, q in wit.items()) == S2, wit
print('cases', tot, 'mismatches', bad)
