import csv,collections,re,sys
rows=list(csv.DictReader(open('instances.csv',encoding='utf-8')))
P=collections.defaultdict(list)
for r in rows:
    m=re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)',r['key'])
    v,k,l=int(m[1]),int(m[2]),int(m[3]); g=tuple(int(x) for x in m[4].split(',') if x)
    P[(v,k,l)].append((g,r['status'],r['id'],r['lean']))
mixed=[]
for p,L in sorted(P.items()):
    st=set(s for _,s,_,_ in L)
    if 'exists' in st and len(L)>1:
        mixed.append(p)
        print(p, ' '.join(f"{r[2]}:{list(r[0])}={r[1][0]}" for r in L))
print(len(mixed))
# params with exists and open
c=sum(1 for p in mixed if any(s=='open' for _,s,_,_ in P[p])); print('with open',c)
print('open in mixed', sum(1 for p in mixed for _,s,_,_ in P[p] if s=='open'))
