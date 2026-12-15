"""Rows killed by the closed form P (p >= v/p + 2, v/p >= 3), by family; also over 'none' rows (consistency)."""
import csv, collections
from rows import *
fam = {l['id']: l['family'] for l in csv.DictReader(open(ROOT + '/scratch/w19/fam/families.tsv', encoding='utf-8'), delimiter='\t')}
cnt = collections.Counter(); ids = []
for rid, st, v, k, lam, inv in rows():
    ps = shape_primes(v, k, lam, inv)
    if any(p >= v // p + 2 and v // p >= 3 for p in ps):
        cnt[(st, fam.get(rid, 'undecided') if st == 'open' else '')] += 1
        if st == 'open': ids.append(rid)
print(cnt); print(' '.join(ids))
