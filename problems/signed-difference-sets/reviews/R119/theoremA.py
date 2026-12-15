"""Test Johnson's 'Theorem A' (a) on known sets: whenever M_t > beta, D^(t) must be a translate of D."""
import json,sys,re,math
from mycheck import parse
def fac(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def vq(n,q):
    c=0
    while n%q==0: n//=q; c+=1
    return c
def test(key,P,N):
    v,k,lam,ms=parse(key); n=k-lam; e=math.lcm(*ms)
    s=len(P)-len(N); beta=lam+min(k,v-s)-s
    qs=list(fac(n)) if n>0 else []
    fired=0; bad=[]
    S={tuple(x):1 for x in P}; S.update({tuple(x):-1 for x in N})
    for t in range(2,e):
        if math.gcd(t,e)!=1: continue
        M=1
        for q in qs:
            eq=e
            while eq%q==0: eq//=q
            pw=set(); x=1%eq if eq>1 else 0
            for _ in range(eq+1): pw.add(x); x=(x*q)%eq if eq>1 else 0
            if (t%eq if eq>1 else 0) in pw or ((-1)%eq if eq>1 else 0) in pw:
                M*=q**max(0,vq(n,q)-vq(v,q))
        if M>beta:
            fired+=1
            T={tuple((t*c)%m for c,m in zip(g,ms)):sg for g,sg in S.items()}
            # translate check: D^(t) = D + c for some c
            g0=next(iter(T)); ok=False
            for h in S:
                c=tuple((a-b)%m for a,b,m in zip(g0,h,ms))
                if all(S.get(tuple((a-cc)%m for a,cc,m in zip(g,c,ms)))==sg for g,sg in T.items()): ok=True;break
            if not ok: bad.append(t)
    return fired,bad
if __name__=='__main__':
    sets=json.load(open(sys.argv[1]))['sets']; tot=0; nb=0; rows=0
    for key,d in sets.items():
        f,b=test(key,d['P'],d['N']); tot+=f; rows+=bool(f)
        if b: nb+=1; print('VIOLATION',key,b[:5])
    print('sets',len(sets),'rows where (a) fires',rows,'(t,row) firings',tot,'violations',nb)
