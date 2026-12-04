import csv, collections, sys
sys.stdout.reconfigure(encoding='utf-8')
R = {r['key']: r for r in csv.DictReader(open('cases.tsv', encoding='utf-8', newline=''), delimiter='\t')}
C = list(csv.DictReader(open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/cases.csv', encoding='utf-8', newline='')))
pairs = collections.Counter()
for r in C:
    k = r['gordon_key']
    if not k: pairs[('BEYOND', r['first_public'][:40], r['first_public_date'])] += 1; continue
    t = R[k]
    pairs[(t['first_public'], t['first_public_date'] if t['first_public'] in ('this-paper',) else '', r['first_public'][:45], r['first_public_date'] if t['first_public'] in ('this-paper',) else '')] += 1
    if t['lean'] != r['lean_theorem']: print('lean differs', k)
    if t['status'] != r['answer']: print('status differs', k, t['status'], r['answer'])
for p, n in sorted(pairs.items(), key=lambda x: -x[1]): print(n, p)
# date consistency per source
d = collections.defaultdict(set)
for r in C: d[r['first_public']].add(r['first_public_date'])
for s, ds in d.items(): print(s[:50], sorted(ds)[:6], len(ds))
