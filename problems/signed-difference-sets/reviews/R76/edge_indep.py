"""Independent recomputation of the G6 ideator's angle A kills (edge splitting).
Reads instances.csv and the merge's decided.tsv; prints verdict lists."""
import csv, re, math, json, sys
from collections import Counter
ROOT = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets'
MERGE = r'F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/merge/decided.tsv'
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')
def v2(x):
    e = 0
    while x % 2 == 0: x //= 2; e += 1
    return e
def primary(f):
    out = []
    for g in f:
        d = 2
        while g > 1:
            if g % d == 0:
                q = 1
                while g % d == 0: g //= d; q *= d
                out.append(q)
            d += 1
    return tuple(sorted(out))
def sc2(w):  # 2^i = -1 mod w (w odd) for some i>=0
    if w <= 2: return True
    seen = set(); y = 1
    while y not in seen:
        seen.add(y)
        if y == w - 1: return True
        y = 2 * y % w
    return False
dec = {}
for r in csv.DictReader(open(MERGE, encoding='utf-8'), delimiter='\t'): dec[r['id']] = r['outcome']
rows = []
for r in csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8')):
    m = KEY.match(r['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3]); f = [int(x) for x in m[4].split(',')]
    st = r['status']
    if st == 'open': st = {'none': 'dnone', 'set': 'dset', 'exists': 'dset', None: 'undec'}.get(dec.get(r['id']), 'd?')
    rows.append((r['id'], v, k, lam, primary(f), st))
idx = {(v, k, lam, pp): (i, st) for i, v, k, lam, pp, st in rows}
res = {}
for i, v, k, lam, pp, st in rows:
    n = k - lam
    if n <= 0: continue
    e = v2(n); a = e // 2
    if a < 1: continue
    U = sorted([q for q in pp if q % 2 == 0], reverse=True)
    if len(U) < 2: continue
    u = sum(v2(q) for q in U); j = v2(U[0])
    V = [q for q in pp if q % 2]; expV = math.lcm(*V) if V else 1
    if not sc2(expV) or j != u - a + 1: continue
    s2 = k + lam * (v - 1); s = math.isqrt(s2)
    assert s * s == s2, (i,)
    E0 = lam % 2 == 0 and (k + lam) % 4 == 0
    E1 = 2 * s <= k + lam
    # halved group: G/<h>, h = 2^(j-1) * generator of a top factor (all choices isomorphic)
    H = list(pp); H.remove(U[0])
    if U[0] > 2: H.append(U[0] // 2)
    H = tuple(sorted(H))
    hk = (v // 2, (k + lam) // 4, lam // 2, H)
    hst = idx.get(hk, ('-', '-')) if E0 else ('-', '-')
    E3 = hst[1] == 'none'
    c = 2 ** (a - 1)
    E4 = None
    if n == 4 ** a and all(q == 2 for q in U[1:]):
        E4 = s2 <= (v - n // 2) * (2 ** a + lam)
    verdict = 'E0' if not E0 else 'E1' if not E1 else 'E3' if E3 else 'E4c' if E4 is False else 'pass'
    res[i] = dict(v=v, k=k, lam=lam, pp=pp, st=st, n=n, a=a, e=e, verdict=verdict, half=hst[0], hst=hst[1])
json.dump(res, open('edge_indep.json', 'w'))
cnt = Counter((d['st'], d['verdict']) for d in res.values())
for key in sorted(cnt): print(key, cnt[key])
for i, d in res.items():
    if d['st'] in ('exists', 'dset') and d['verdict'] != 'pass': print('CONTROL FAIL', i, d)
