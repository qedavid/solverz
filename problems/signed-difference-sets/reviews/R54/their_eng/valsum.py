import json, glob, collections
c = collections.Counter(); bad = []
rows = 0
for fn in glob.glob('val_*.jsonl'):
    for l in open(fn):
        d = json.loads(l); rows += 1
        for r in d['res']:
            if r[0] == 'ERROR': c['ERROR'] += 1; bad.append((d['id'], d['key'], r)); continue
            verdict = r[7]
            kind = 'contr' if r[0] == 'contr' else 'chan'
            c[(kind, verdict.split()[0])] += 1
            if verdict.startswith('DIFF'): bad.append((d['id'], d['key'], r))
            if verdict == 'n/a':
                c[(kind, 'orig ok' if r[1] else 'orig cut', 'spec ok' if r[4] else 'spec cut')] += 1
print(rows, 'rows'); 
for k, v in sorted(c.items(), key=str): print(k, v)
for b in bad[:20]: print(b)
