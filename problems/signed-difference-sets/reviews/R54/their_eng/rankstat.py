# rankstat.py: largest lattice rank used per decided row (after descent), from the run records.
import json, glob, collections
best = {}
for fn in sorted(glob.glob('cyc*_[0-9].jsonl') + glob.glob('nc*_[0-9].jsonl')):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        if d['status'] not in ('none', 'exists'): continue
        r = (d.get('spec') or {}).get('rank')
        if r is None: continue
        best[d['id']] = (d['status'], r, (d.get('spec') or {}).get('nodes'))
c = collections.Counter()
for st, r, nodes in best.values():
    c[(st, '<=2' if r <= 2 else '<=4' if r <= 4 else '<=8' if r <= 8 else '<=16' if r <= 16 else '>16')] += 1
print('A3 rows with a recorded rank:', len(best)); print(sorted(c.items()))
nodes = sorted(n for st, r, n in best.values() if n is not None and st == 'none')
if nodes: print('search nodes (nc runs, none rows): n =', len(nodes), 'median', nodes[len(nodes) // 2], 'max', nodes[-1], '90%', nodes[int(len(nodes) * 0.9)])
