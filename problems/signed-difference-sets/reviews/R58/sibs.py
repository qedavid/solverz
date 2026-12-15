"""Own code: for each H88 row, rows on the same group with the same n that have a set (instances.csv 'exists', or a set
in the structure round's sets.tsv) -> positive controls sharing the channel lists (lists depend on n, V, u, |U|/u, k)."""
import csv, re, collections
from rows import out
W = r'problems/signed-difference-sets/instances.csv'
S = r'problems/signed-difference-sets/scratch/ideator/2026-11-15-structure/sets.tsv'
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
inst = list(csv.DictReader(open(W, encoding='utf-8')))
sets = {l.split('\t')[0] for l in open(S, encoding='utf-8')}
by = collections.defaultdict(list)
for r in inst:
    v, k, lam, inv = KEY.fullmatch(r['key']).groups()
    by[(inv, int(k) - int(lam))].append((r['id'], r['key'], r['status'], r['id'] in sets))
hits = {}
for o in out:
    v, k, lam, inv = KEY.fullmatch(o['key']).groups()
    sib = [s for s in by[(inv, int(k) - int(lam))] if s[0] != o['id'] and (s[2] == 'exists' or s[3])]
    if sib: hits[o['id']] = (o['key'], o['rule'], o['nU'], sib)
print(len(hits), 'H88 rows have a same-group same-n row with a set')
for i, (k, r, u, s) in sorted(hits.items(), key=lambda t: -t[1][2])[:40]: print(i, k, r, u, [x[:2] for x in s][:3])
