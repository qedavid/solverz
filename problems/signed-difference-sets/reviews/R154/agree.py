"""Claim C.4 'Wherever a source and our results both decide a case, they agree': check cases.tsv claims vs status."""
import csv, os, collections as C
P2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'papers', 'P2')
rows = list(csv.DictReader(open(os.path.join(P2,'data','cases.tsv'),encoding='utf-8'), delimiter='\t'))
bad = C.Counter(); ex = {}
kinds = C.Counter()
for r in rows:
    for c in filter(None, r['claims'].split(';')):
        parts = c.split(':')
        src, ans = parts[0], parts[1]
        kinds[(src, ans)] += 1
        if r['status'] in ('none','exists') and ans in ('none','exists') and ans != r['status']:
            bad[(src, r['census'])] += 1; ex.setdefault((src, r['census']), (r['id'], r['key'], r['status'], c))
print('disagreements', dict(bad)); print(ex)
print(sorted(kinds.items())[:40])
