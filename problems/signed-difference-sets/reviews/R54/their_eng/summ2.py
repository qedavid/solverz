import json, glob, collections, sys, re
pat = sys.argv[1]
c = collections.Counter(); rows = []
for fn in sorted(glob.glob(pat)):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        rows.append(d)
        c[(d['status'], re.sub(r'\d+', '#', d['reason'])[:60])] += 1
print(len(rows))
for k, v in sorted(c.items()): print('  ', k, v)
if '-v' in sys.argv:
    for d in rows:
        if d['status'] != 'undecided': print(d['id'], d['key'], d['status'], d['reason'][:50], d['wall'])
