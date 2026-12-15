"""Exact check of the five sets in the search round's sets.tsv: D D^(-1) = (k - lam) + lam G on Z_v (own code)."""
import csv
S=r"F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-search/sets.tsv"
for r in csv.DictReader(open(S,encoding='utf-8'),delimiter='\t'):
    v,k,lam=int(r['v']),int(r['k']),int(r['lam'])
    assert r['group']==f'[{v}]'
    P=[int(x) for x in r['plus'].split()]; N=[int(x) for x in r['minus'].split()]
    d=[0]*v
    for x in P: d[x]+=1
    for x in N: d[x]-=1
    ok = len(set(P))==len(P) and len(set(N))==len(N) and not set(P)&set(N) and len(P)+len(N)==k
    for g in range(1,v):
        if sum(d[x]*d[(x+g)%v] for x in range(v))!=lam: ok=False; break
    print(r['id'],(v,k,lam),'|P|',len(P),'|N|',len(N),'exact SDS:',ok)
