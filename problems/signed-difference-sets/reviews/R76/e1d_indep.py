"""Independent E1_d (A6) scan (exploration): rows with v2(n) = 2a >= 2 (and, separately, odd v2(n), a = floor),
2 s.c. mod exp V, d = u - a + 1 - j >= 0: 2|s| <= n + 2^(d+1) lam."""
import csv, re, math
from collections import Counter
from edge_indep import KEY, ROOT, MERGE, v2, primary, sc2
dec = {r['id']: r['outcome'] for r in csv.DictReader(open(MERGE, encoding='utf-8'), delimiter='\t')}
tab = Counter(); hits = []
for r in csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8')):
    m = KEY.match(r['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3]); pp = primary([int(x) for x in m[4].split(',')])
    st = r['status']
    if st == 'open': st = {'none': 'dnone', 'set': 'dset', 'exists': 'dset'}.get(dec.get(r['id']), 'undec')
    n = k - lam
    if n <= 0 or v2(n) < 2: continue
    a = v2(n) // 2
    U = sorted([q for q in pp if q % 2 == 0], reverse=True)
    if not U: continue
    u = sum(v2(q) for q in U); j = v2(U[0]); d = u - a + 1 - j
    V = [q for q in pp if q % 2]
    if d < 0 or not sc2(math.lcm(*V) if V else 1): continue
    s = math.isqrt(k + lam * (v - 1))
    ok = 2 * s <= n + 2 ** (d + 1) * lam
    tab[(st, 'pass' if ok else 'E1_d', 'even' if v2(n) % 2 == 0 else 'odd')] += 1
    if not ok and st not in ('none',): hits.append((r['id'], r['key'], st, d))
for key in sorted(tab): print(key, tab[key])
print(hits)
