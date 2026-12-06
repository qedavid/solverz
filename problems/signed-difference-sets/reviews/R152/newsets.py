# R152: 10.3's 457 sets: parameter sets, those with no v2.0 set on any group, first public records, lambda, k(k-1) vs lambda(v-1).
import csv, collections
rows=list(csv.DictReader(open('papers/P2/data/cases.tsv',encoding='utf-8'),delimiter='\t'))
def trip(r): v,k,l=r['key'][4:].split(',[')[0].split(','); return int(v),int(k),int(l)
ours=[r for r in rows if r['census']=='ours' and r['status']=='exists']
T={trip(r) for r in ours}; print('sets',len(ours),'triples',len(T))
v2yes={trip(r) for r in rows if r['gordon_v2.0'] in ('Yes','All')}
print('triples with no v2.0 set on any group',len(T-v2yes))
print('lambda<=0',sum(1 for t in T if t[2]<=0),'k(k-1)=lam(v-1)',sum(1 for v,k,l in T if k*(k-1)==l*(v-1)))
print('first public',collections.Counter(r['first_public'] for r in ours))
print('johnson set verified',sum('johnson:exists:set-verified' in r['claims'] for r in ours))
# triples new relative to v2.0 AND Johnson
jy={trip(r) for r in rows if 'johnson:exists' in r['claims']}
print('triples with no set in v2.0 nor Johnson',len(T-v2yes-jy))
ex_other={trip(r) for r in rows if r['status']=='exists' and r['census']!='ours'}
print('triples with no other set in our status column',len(T-ex_other))
for t in sorted((T-v2yes)&ex_other):
    print(t,[(r['key'],r['census'],r['gordon_v2.0'],r['first_public']) for r in rows if trip(r)==t and r['census']!='ours' and r['status']=='exists'])
print('ex101: smallest of 457 by v',sorted(T)[:3])
