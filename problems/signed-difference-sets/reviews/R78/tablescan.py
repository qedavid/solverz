"""A3 over the whole table with own code: kills per status; any 'exists' row killed refutes A3."""
import csv, re, math, collections
from rowcheck import ROOT, fac, analyse, a3
rows = list(csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8')))
tally = collections.Counter(); bad = []; conf = collections.Counter(); kills = []
for x in rows:
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key'])
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); factors = [int(t) for t in m[4].split(',')]
    n = k - lam
    if n <= 0: continue
    hit = False; isconf = False
    for p in fac(math.gcd(v, n)):
        r = analyse(v, k, lam, factors, p)
        if r is None: continue
        if r['F'] < r['pa']: isconf = True
        kill, why = a3(r, k)
        if kill: hit = True
    if isconf: conf[x['status']] += 1
    if hit:
        tally[x['status']] += 1; kills.append(x['id'])
        if x['status'] == 'exists': bad.append(x['id'])
print('confined rows by status', dict(conf))
print('A3 kills by status', dict(tally))
print('exists rows killed:', bad)
open('a3_kills.txt', 'w').write('\n'.join(kills))
