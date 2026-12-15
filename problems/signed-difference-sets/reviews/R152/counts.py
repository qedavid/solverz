# R152: independent recount of Section 10's flow numbers from cases.tsv and instances.csv.
import csv, collections
rows=list(csv.DictReader(open('papers/P2/data/cases.tsv',encoding='utf-8'),delimiter='\t'))
inst={r['id']:r for r in csv.DictReader(open('instances.csv',encoding='utf-8'))}
hwids={r['id'] for r in rows if 'He' in inst[r['id']]['evidence'] and 'Wu' in inst[r['id']]['evidence']}
hw=[r for r in rows if r['id'] in hwids]
print('He-Wu evidence',len(hw),collections.Counter(r['status'] for r in hw), collections.Counter(r['gordon_v1.2'] for r in hw))
print(collections.Counter(inst[r['id']]['evidence'][:50] for r in hw if r['status']=='exists'))
snap=[r for r in rows if r['gordon_v1.2']=='Open' and r['id'] not in hwids]
print('snapshot',len(snap))
dec=[r for r in snap if r['gordon_v2.0']!='Open']
print('v2 decides',len(dec),collections.Counter(r['gordon_v2.0'] for r in dec))
we=[r for r in dec if r['lean']]
print('we settle',len(we),'first',collections.Counter(r['first_public'] for r in we))
print('v2 decided not by us', [(r['key'],r['gordon_v2.0'],r['status']) for r in dec if not r['lean']])
bad=[r['key'] for r in we if not ((r['gordon_v2.0']=='No' and r['status']=='none') or (r['gordon_v2.0'] in('Yes','All') and r['status']=='exists'))]
print('disagree',bad)
print('v2 open & v1.2 not open', sum(1 for r in rows if r['gordon_v2.0']=='Open' and r['gordon_v1.2']!='Open'))
print('v2 open & HeWu', sum(1 for r in hw if r['gordon_v2.0']=='Open'))
vs=[int(r['key'][4:].split(',')[0]) for r in rows]; ls=[int(r['key'][4:].split(',')[2]) for r in rows]
print('v range',min(vs),max(vs),'lam range',min(ls),max(ls))
