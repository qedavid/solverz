"""Collect, for each H88 row, the structure round's jsonl record that decided it (read-only)."""
import json, glob, os, collections, math, sys
S = r'problems/signed-difference-sets/scratch/ideator/2026-11-15-structure'
H = r'problems/signed-difference-sets/scratch/handover/rows/H88.tsv'
rows = [l.rstrip('\n').split('\t') for l in open(H, encoding='utf-8')][1:]
ids = {r[0]: r for r in rows}
rec = collections.defaultdict(list)
for f in sorted(glob.glob(S + '/eng/*.jsonl')):
    for l in open(f, encoding='utf-8'):
        try: d = json.loads(l)
        except Exception: continue
        if d.get('id') in ids: rec[d['id']].append((os.path.basename(f), d))
res = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(S + '/results.tsv', encoding='utf-8')}
out = []
for i, r in ids.items():
    nones = [(f, d) for f, d in rec[i] if d.get('status') == 'none']
    ex = [(f, d) for f, d in rec[i] if d.get('status') == 'exists']
    rule = res[i][2][:2]
    f, d = nones[-1] if nones else (None, {})
    U = d.get('U'); nU = math.prod(U) if U else None
    out.append(dict(id=i, key=r[1], rule=rule, file=f, U=U, V=d.get('V'), nU=nU, reason=d.get('reason'), nrec=len(rec[i]), nex=len(ex), d=d))
if __name__ == '__main__':
    c = collections.Counter((o['rule'], o['nU']) for o in out)
    for k in sorted(c, key=lambda x: (x[0], x[1] or 0)): print(k, c[k])
    print('rows with an exists record:', [o['id'] for o in out if o['nex']])
    print('rows without none record:', [o['id'] for o in out if not o['file']])
    print(collections.Counter(o['reason'][:40] for o in out if o['reason']))
    print(collections.Counter(o['file'][:2] for o in out if o['file']))
