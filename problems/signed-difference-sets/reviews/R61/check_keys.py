# Check (4a): each H90 row's key/status in the worktree instances.csv; parameters consistent; O3 run lines use same key.
import csv, re, glob, os, math
WT = r'problems/signed-difference-sets/instances.csv'
MAIN = r'problems/signed-difference-sets/instances.csv'
H = r'problems/signed-difference-sets/scratch/handover/rows/H90.tsv'
O3 = r'problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/O3-engines'
def load(p): return {r['id']: r for r in csv.DictReader(open(p, encoding='utf-8'))}
wt, mn = load(WT), load(MAIN)
rows = [l.rstrip('\n').split('\t') for l in open(H, encoding='utf-8')][1:]
bad = 0
for r in rows:
    i, key = r[0], r[1]
    w = wt.get(i); m = mn.get(i)
    if w is None or w['key'] != key: print('KEY MISMATCH', i, key, w and w['key']); bad += 1; continue
    v, k, l, g = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key).groups()
    v, k, l = int(v), int(k), int(l); g = list(map(int, g.split(',')))
    n = k - l; s2 = n + l * v; s = math.isqrt(s2) if s2 >= 0 else -1
    ok = math.prod(g) == v and all(g[t+1] % g[t] == 0 for t in range(len(g)-1)) and n > 0 and s*s == s2 and (k+s) % 2 == 0 and k <= v
    print(i, key, 'wt:', w['status'], 'main:', m['status'] if m else '-', 'n=%d s=%d' % (n, s), '' if ok else 'PARAM-FAIL')
    bad += not ok
# keys used in O3 run lines for these ids
keys = {r[0]: r[1] for r in rows}
for f in glob.glob(os.path.join(O3, 'runs', '*.tsv')):
    for l in open(f, encoding='utf-8'):
        a = l.split('\t')
        if a[0] in keys and len(a) > 1 and a[1].startswith('SDS') and a[1] != keys[a[0]]:
            print('RUN KEY MISMATCH', f, a[0], a[1]); bad += 1
print('bad', bad)
