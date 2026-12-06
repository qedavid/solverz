# R152: settled cases with two primes dividing gcd(v, n), by settling family and criterion.
import csv, collections
from math import gcd
rows=list(csv.DictReader(open('papers/P2/data/cases.tsv',encoding='utf-8'),delimiter='\t'))
def primes(x): return [p for p in range(2,x+1) if x%p==0 and all(p%q for q in range(2,int(p**.5)+1))]
c=collections.Counter(); tot=collections.Counter()
for r in rows:
    if r['gordon_v2.0']!='Open': continue
    v,k,l=map(int,r['key'][4:].split(',[')[0].split(',')); n=k-l
    if n==0: continue
    if len(primes(gcd(v,abs(n))))>=2:
        tot[r['census']]+=1
        if r['census']=='ours': c[(r['sieve_family'],r['sieve_criterion'])]+=1
print(tot); print(c.most_common(12))
