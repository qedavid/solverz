# R152: recount Section 10.5 and Problem 4 numbers from cases.tsv, typology.tsv, e-audit.tsv.
import csv, collections, math
from math import gcd
rd=lambda p: list(csv.DictReader(open(p,encoding='utf-8'),delimiter='\t'))
rows=rd('papers/P2/data/cases.tsv'); by={r['id']:r for r in rows}
ns=[r for r in rows if r['census']=='not-settled']
def parse(key):
    a=key[4:-1]; head,ms=a.split(',[')
    v,k,l=map(int,head.split(',')); ms=[int(x) for x in ms.rstrip(']').split(',')]
    return v,k,l,ms
P=[(r,)+parse(r['key']) for r in ns]
print('cases',len(P),'triples',len({(v,k,l) for r,v,k,l,ms in P}),'vmax',max(v for r,v,k,l,ms in P))
print('cyclic',sum(len(ms)==1 for r,v,k,l,ms in P),'square n',sum(math.isqrt(k-l)**2==k-l for r,v,k,l,ms in P))
op=[x for x in P if not x[0]['claims'].replace('gordon-v2.0','').strip(';') or all(c.startswith('gordon') for c in x[0]['claims'].split(';') if c)]
print('open everywhere',len(op),'triples',len({(v,k,l) for r,v,k,l,ms in op}))
op.sort(key=lambda x:(x[1],x[2],x[3])); print('smallest open',op[0][0]['key'])
print('v<200 not settled',sum(1 for x in P if x[1]<200),'all claimed?',all(x[0]['claims'] and any(not c.startswith('gordon') for c in x[0]['claims'].split(';') if c) for x in P if x[1]<200))
def ppow(n):
    f=[p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,int(p**.5)+1))]; return f
same=sum(1 for r,v,k,l,ms in P if len(ppow(v))==1 and ppow(abs(k-l))==ppow(v))
print('p-group with n power of p',same)
om=[x for x in P if abs(math.isqrt(x[2]+x[3]*(x[1]-1)))==x[2]-2 and math.isqrt(x[2]+x[3]*(x[1]-1))**2==x[2]+x[3]*(x[1]-1)]
print('|s|=k-2',len(om),'open',sum(1 for x in om if x in op))
ty=rd('papers/P2/data/open/typology.tsv')
print(collections.Counter(t['type'] for t in ty))
ea=rd('papers/P2/data/open/e-audit.tsv'); print('e-audit new',collections.Counter(e['new'] for e in ea))
E={e['id'] for e in ea if e['new']=='E'}
print('E among not settled',len(E & {r['id'] for r in ns}),'E with johnson',sum(1 for i in E if i in by and by[i]['census']=='not-settled' and 'johnson' in by[i]['claims']))
opid={x[0]['id'] for x in op}
print('E among open-everywhere',len(E&opid))
kinds=collections.Counter()
for i in E:
    if i in by and by[i]['census']=='not-settled':
        ks={c.split(':')[2] for c in by[i]['claims'].split(';') if c and not c.startswith('gordon')}
        kinds[tuple(sorted(ks))]+=1
print('E by other-source evidence',kinds)
