"""Compare every row theorem of C104-C107 with its instances.csv row (group, v, k, lambda, status)."""
import csv, re, sys, glob, os
from collections import Counter
ROOT = os.path.join(os.path.dirname(__file__), '..', '..', '..')
L = os.path.join(ROOT, 'lean', 'SignedDifferenceSets')
rows = {r['id']: r for r in csv.DictReader(open(os.path.join(ROOT, 'instances.csv'), encoding='utf-8'))}

def pp(ms):
    """multiset of prime-power cyclic factors"""
    out = Counter()
    for m in ms:
        x, p = m, 2
        while x > 1:
            if x % p == 0:
                q = 1
                while x % p == 0:
                    x //= p; q *= p
                out[q] += 1
            p += 1
    return out

THM = re.compile(r'theorem\s+(n\d+)_not_hasSDS\s*:\s*¬\s*HasSDS\s*\(([^)]*(?:\([^)]*\))?[^)]*)\)\s+(\d+)\s+\(?(-?\s*\d+)\)?', re.S)
res = {}
for folder in ['IndexQRows', 'IndexQSignRows', 'OneZeroRows']:
    for f in sorted(glob.glob(os.path.join(L, folder, '*.lean'))):
        txt = open(f, encoding='utf-8').read()
        nthm = len(re.findall(r'^theorem', txt, re.M))
        found = THM.findall(txt)
        for name, grp, k, lam in found:
            ms = [int(x) for x in re.findall(r'ZMod\s+(\d+)', grp)]
            res.setdefault(name, []).append((folder + '/' + os.path.basename(f), grp.strip(), ms, int(k), int(lam.replace(' ', ''))))
        print(f'{folder}/{os.path.basename(f)}: {nthm} theorems, {len(found)} row theorems parsed')
bad = 0
stat = Counter()
for name, lst in sorted(res.items(), key=lambda x: int(x[0][1:])):
    for (f, grp, ms, k, lam) in lst:
        nid = 'N' + name[1:]
        r = rows[nid]
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
        v0, k0, l0 = int(m[1]), int(m[2]), int(m[3])
        g0 = [int(x) for x in m[4].split(',')]
        v = 1
        for x in ms: v *= x
        ok = (v == v0 and k == k0 and lam == l0 and pp(ms) == pp(g0))
        stat[(f.split('/')[0], r['status'])] += 1
        if not ok or r['status'] == 'exists':
            bad += 1
            print('MISMATCH', nid, f, grp, k, lam, r['key'], r['status'])
dups = [n for n, l in res.items() if len(l) > 1]
print('duplicates', dups)
for kk, vv in sorted(stat.items()): print(kk, vv)
print('total row theorems', sum(len(l) for l in res.values()), 'bad', bad)

# claim lists vs open row theorems
import itertools
def claim_rows(cid):
    t = open(os.path.join(ROOT, 'claims', cid + '.md'), encoding='utf-8').read()
    seg = t.split('**Rows.**')[1].split('\n**')[0]
    seg = seg.split('Part08')[0].split('Part01 also')[0].split('The other')[0]
    return set(re.findall(r'N\d+', seg))
openby = {}
for name, lst in res.items():
    nid = 'N' + name[1:]
    if rows[nid]['status'] == 'open':
        openby.setdefault(lst[0][0].split('/')[0] + ('/P02' if 'Part02' in lst[0][0] and 'IndexQRows' in lst[0][0] else ''), set()).add(nid)
for cid, key in [('C104', 'IndexQRows'), ('C106', 'IndexQRows/P02'), ('C105', 'IndexQSignRows'), ('C107', 'OneZeroRows')]:
    c = claim_rows(cid); o = openby.get(key, set())
    print(cid, len(c), len(o), 'claim-not-lean', sorted(c - o), 'lean-not-claim', sorted(o - c))
