"""Lane 5: recount Table 16 (per source: decides, settled/verified/not settled, evidence kinds, first records)."""
import csv, collections, sys
r = list(csv.DictReader(open(sys.argv[1] + '/papers/P2/data/cases.tsv', encoding='utf-8'), delimiter='\t'))
o = [x for x in r if x['gordon_v2.0'] == 'Open']
grp = {'ours': 'settled', 'johnson': 'verified', 'published': 'verified', 'not-settled': 'not settled'}
D = collections.defaultdict(collections.Counter)
E = collections.defaultdict(collections.Counter)
V = collections.defaultdict(collections.Counter)
for x in o:
    srcs = collections.defaultdict(list)
    for c in x['claims'].split(';'):
        if c:
            s, v, e = c.split(':')
            srcs[s].append(e)
            V[s][v] += 1
    for s, es in srcs.items():
        D[s][grp[x['census']]] += 1
        D[s]['decides'] += 1
        for e in set(es):
            E[s][e] += 1
for s in D:
    print(s, dict(D[s]), dict(E[s]), dict(V[s]))
fp = collections.Counter(x['first_public'] for x in o if x['census'] == 'ours')
fps = collections.Counter(x['first_public'] for x in o if x['census'] == 'ours' and x['status'] == 'exists')
print('first record cases', fp); print('first record sets', fps)
# verdict conflicts with ours
conf = 0
for x in o:
    for c in x['claims'].split(';'):
        if c:
            s, v, e = c.split(':')
            if x['status'] in ('none', 'exists') and v != x['status']:
                conf += 1; print('CONFLICT', x['id'], x['key'], c, x['status'])
print('conflicts', conf)
