import json, glob, collections, sys, re
pat = sys.argv[1] if len(sys.argv) > 1 else 'p1_*.jsonl'
seen = {}
for fn in sorted(glob.glob(pat)):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        seen.setdefault(d['id'], d)
c = collections.Counter(); cuts = collections.Counter(); byold = collections.Counter()
for d in seen.values():
    c[d['status']] += 1
    old = 'contr cut' if d['old_reason'].startswith('contraction') else ('join cut' if d['old_reason'] == 'join cut' else 'chan cut')
    byold[(old, d['status'], re.sub(r'\d+(,\d+)*', '#', d['reason'])[:60])] += 1
    for ch in d.get('channels', []):
        if 'cut' in ch: cuts[('chan', re.sub(r'\d+', '#', ch['cut']))] += 1
    cs = d.get('contr_spec', {})
    if 'cut' in cs: cuts[('contr', re.sub(r'\d+', '#', cs['cut']))] += 1
print(len(seen), dict(c))
for k, v in sorted(byold.items()): print('  ', k, v)
print('list cuts:', sorted(cuts.items(), key=lambda t: -t[1]))
if '-v' in sys.argv:
    for d in seen.values():
        if d['status'] != 'undecided': print(d['id'], d['key'], d['status'], d['reason'], '|', d['old_reason'])
