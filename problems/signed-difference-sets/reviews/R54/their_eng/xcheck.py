# xcheck.py: my results.tsv against the search agent's results.tsv (read-only): rows both decided.
import csv, collections, os
HERE = os.path.dirname(os.path.abspath(__file__))
TAB = chr(9)
mine = {r['id']: r for r in csv.DictReader(open(os.path.join(HERE, '..', 'results.tsv'), encoding='utf-8'), delimiter=TAB)}
theirs = {}
with open(os.path.join(HERE, '..', '..', '2026-11-15-search', 'results.tsv'), encoding='utf-8') as f:
    rd = csv.reader(f, delimiter=TAB)
    head = next(rd)
    for p in rd:
        if len(p) < 4: continue
        theirs[p[0]] = p[3].strip().lower()
norm = {'none': 'none', 'set': 'set', 'exists': 'set', 'found': 'set'}
c = collections.Counter(); bad = []
for rid, r in mine.items():
    if rid not in theirs: continue
    t = norm.get(theirs[rid], theirs[rid])
    c[(r['outcome'], t, r['domain'].split(',')[0])] += 1
    if t in ('none', 'set') and t != r['outcome']: bad.append((rid, r['key'], r['outcome'], t))
print('header of theirs:', head)
for k, v in sorted(c.items()): print(k, v)
print('contradictions:', bad)
