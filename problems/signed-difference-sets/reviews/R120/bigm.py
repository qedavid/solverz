import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
from collections import Counter
import thm, run
from dp import only_monomial
thm.monomial_only_brute = only_monomial
R = sys.argv[1]
hits = Counter()
items = run.load_objects(R + '/objects') + run.load_johnson(R + '/scratch/johnson/raw/data/sds-2026-11-v1.1/sets.json')
for name, ms, D, info in items:
    S = thm.SDS(ms, D)
    if not S.ok or S.n <= 0: continue
    for t in thm.units(S.e):
        if t == 1: continue
        M = S.Mt(t)
        if 'c' in thm.clauses(S, M) and 'a' not in thm.clauses(S, M):
            for d in thm.divisors(M):
                m = S.n // d
                import math
                if math.gcd(m, S.v) == 1 and thm.rigid(m, tuple(S.ms)):
                    hits['m=1' if m == 1 else ('m<=12' if m <= 12 else 'm>12')] += 1; break
print(dict(hits))
