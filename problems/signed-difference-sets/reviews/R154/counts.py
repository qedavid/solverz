"""Counts from papers/P2/data/cases.tsv: status x first_public, census classes."""
import csv, os, collections as C
P2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'papers', 'P2')
rows = list(csv.DictReader(open(os.path.join(P2,'data','cases.tsv'),encoding='utf-8'), delimiter='\t'))
print('rows', len(rows))
for col in ['gordon_v2.0','status','sieve_family','census']:
    print(col, C.Counter(r[col] for r in rows).most_common(30))
open2 = [r for r in rows if r['gordon_v2.0'] not in ('Yes','No','All')]
print('v2 values', C.Counter(r['gordon_v2.0'] for r in rows))
ours = [r for r in rows if r['lean'] or r['solution']]
print('lean or solution', len(ours))
print('status among v2-open', C.Counter(r['status'] for r in rows if r['gordon_v2.0']=='Open').most_common())
st = C.Counter((r['status'], r['first_public']) for r in rows if r['gordon_v2.0']=='Open')
for k,v in sorted(st.items(), key=lambda x:-x[1]): print(k, v)
print('--- census=ours by status, first_public')
o = [r for r in rows if r['census']=='ours']
for k,v in C.Counter((r['status'], r['first_public']) for r in o).most_common(): print(k, v)
print('ours exists', sum(r['status']=='exists' for r in o), 'ours none', sum(r['status']=='none' for r in o))
print('others first', sum(r['first_public'] not in ('ours','') for r in o), 'ex', sum(r['first_public'] not in ('ours','') and r['status']=='exists' for r in o))
print('--- census=published / johnson rows first_public')
for c in ('published','johnson'):
    print(c, C.Counter((r['status'],r['first_public']) for r in rows if r['census']==c).most_common())
print('triples ours exists', len({r['key'].split(',[')[0] for r in o if r['status']=='exists'}))
