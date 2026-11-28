# For each case (i)/(ii) parameter set with n = 4^t, t = 3..8: is 2 self-conjugate mod w = v/2 (i.e. -1 in <2> mod w)?
# If yes, Turyn/Ma-type argument (all chi(W) divisible by 2^t) excludes the set in EVERY abelian group of order v with Sylow-2 = Z_2.
# (Written to check the claim; the exclusion argument itself is the standard one, see report.)
from math import gcd
import sys
sys.path.insert(0,'.')
def factor(x):
    f={}; p=2
    while p*p<=x:
        while x%p==0: f[p]=f.get(p,0)+1; x//=p
        p+=1
    if x>1: f[x]=f.get(x,0)+1
    return f
def is_sc(q,m):
    # -1 in <q> mod m ?  brute via multiplicative order; m up to ~1e9: iterate powers until order (bounded by phi) -- use baby approach
    if m==1: return True
    if gcd(q,m)!=1: return False
    # order of q mod m via factorisation of phi (carmichael-like): compute order, then check if -1 in subgroup <q>: -1 in <q> iff order even and q^(ord/2) == -1
    # (cyclic subgroup of Z_m^*: -1 in <q> iff q^(ord/2) = -1, since the unique element of order 2 in a cyclic group <q> is q^(ord/2))
    phi=1
    for p,e in factor(m).items(): phi*= (p-1)*p**(e-1)
    o=phi
    for p in factor(phi):
        while o%p==0 and pow(q,o//p,m)==1: o//=p
    if o%2: return False
    return pow(q,o//2,m)==m-1
def v_of(n,lam): return (n*n-n)//lam+2*n+lam
for t in range(3,9):
    n=4**t
    out=[]
    cases=[(2*m,'i') for m in range(1,n//2,2) if (n-1)%m==0 and 2*m<n]+[(n//2,'ii')]
    for lam,c in cases:
        v=v_of(n,lam); w=v//2
        out.append((c,v,n+lam,lam,is_sc(2,w)))
    print(f"t={t} n={n}")
    for c,v,k,lam,sc in out: print(f"   ({c}) ({v},{k},{lam}) w=v/2={v//2} 2 sc mod w: {sc}")
