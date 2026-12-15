# a1stat.py: A1 (spectral lists + join) by the cause the join had given, and by |U|.
import json, glob, collections, math, re
best = {}
for fn in sorted(glob.glob('p[123456]_*.jsonl')):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        if d['id'] not in best or (best[d['id']]['status'] == 'undecided' and d['status'] != 'undecided'): best[d['id']] = d
c = collections.Counter(); why = collections.Counter(); kind = collections.Counter()
for d in best.values():
    old = 'contraction list cut' if d['old_reason'].startswith('contraction') else ('join cut' if d['old_reason'] == 'join cut' else 'channel lists cut')
    nU = math.prod(d.get('U') or [1])
    b = '<=9' if nU <= 9 else '10-16' if nU <= 16 else '17-32' if nU <= 32 else '>32'
    c[(old, b, d['status'])] += 1
    if d['status'] == 'undecided':
        lists_cut = any('cut' in ch for ch in d.get('channels', [])) or not d.get('contraction', {}).get('complete', False)
        why[(old, 'a list still cut' if lists_cut else 'every list complete, join cut')] += 1
    elif d['status'] == 'none': kind[re.sub(r'\d+', '#', d['reason'])[:45]] += 1
print('rows:', len(best))
for old in ('channel lists cut', 'contraction list cut', 'join cut'):
    for b in ('<=9', '10-16', '17-32', '>32'):
        tot = sum(v for (o, bb, s), v in c.items() if o == old and bb == b)
        if tot: print(f"  {old:22s} |U| {b:6s} run {tot:4d}  none {c[(old, b, 'none')]:4d}  set {c[(old, b, 'exists')]:3d}  undecided {c[(old, b, 'undecided')]:4d}")
print('undecided:', dict(why)); print('none by:', dict(kind))
