"""Section 10.1: of the 134 cases v2.0 decides after He and Wu, how many have a Lean theorem (cases.tsv 'lean') vs a Solution."""
import csv, os, collections as C
P2 = os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','papers','P2')
rows = list(csv.DictReader(open(os.path.join(P2,'data','cases.tsv'),encoding='utf-8'), delimiter='\t'))
d = [r for r in rows if r['gordon_v1.2']=='Open' and r['gordon_v2.0']!='Open' and 'he-wu:' not in r['claims']]
print('decided by v2.0 after He-Wu', len(d))
print('lean', sum(1 for r in d if r['lean']), 'solution', sum(1 for r in d if r['solution']), 'lean no solution', sum(1 for r in d if r['lean'] and not r['solution']))
x = [r for r in d if r['lean'] and not r['solution']]
print(C.Counter((r['status'], r['first_public'], r['lean'].split('.')[1]) for r in x))
for r in x[:5]: print(r['id'], r['key'], r['lean'], r['first_public'])
print('status of lean ones', C.Counter(r['status'] for r in d if r['lean']))
