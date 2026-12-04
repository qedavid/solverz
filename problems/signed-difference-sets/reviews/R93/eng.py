"""Independent engine (refuter G456): integer vectors on V = prod Z_m (odd), constant on the linear orbits of a group M of
units, with per-orbit allowed values, exact square sum, sum in a target set, and autocorrelation n0 at 0, mu elsewhere.
DFS over orbits (largest first) with character pruning: |chi(X)|^2 = n0 - mu for chi != 1. Written from scratch;
shares no code with scratch/ideator/g456w."""
import itertools, math
from math import gcd
import numpy as np

def pf(n):
    s=[];d=2
    while d*d<=n:
        if n%d==0:
            s.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: s.append(n)
    return s

def lcm(a,b): return a*b//gcd(a,b)

def mult_group(n, Vf):
    """{t mod e : t = q^f mod e for every prime q | n}, e = exp V; units only. n with no prime -> all units."""
    e=1
    for m in Vf: e=lcm(e,m)
    if e==1: return [1]
    units=[t for t in range(1,e+1) if gcd(t,e)==1] if e>1 else [1]
    S=set(t%e for t in units)
    for q in pf(n):
        if e%q==0: raise ValueError('q | exp V')
        P=set(pow(q,f,e) for f in range(0,e+1))
        S&=P
    return sorted(S)

class Space:
    def __init__(self, Vf):
        self.Vf=list(Vf); self.N=math.prod(Vf)
        self.pts=list(itertools.product(*[range(m) for m in Vf]))
        self.idx={p:i for i,p in enumerate(self.pts)}
        self.shape=tuple(Vf)
    def mul(self,t,p): return tuple((t*a)%m for a,m in zip(p,self.Vf))
    def add(self,p,q): return tuple((a+b)%m for a,b,m in zip(p,q,self.Vf))
    def orbits(self, M):
        lab=[-1]*self.N; orbs=[]
        for i,p in enumerate(self.pts):
            if lab[i]>=0: continue
            o=sorted(set(self.idx[self.mul(t,p)] for t in M))
            for j in o: lab[j]=len(orbs)
            orbs.append(o)
        return orbs, lab
    def autocorr(self, X):
        A=X.reshape(self.shape).astype(float)
        F=np.fft.fftn(A)
        return np.rint(np.real(np.fft.ifftn(np.abs(F)**2))).astype(np.int64).ravel()
    def chartab(self, orbs):
        """F[o] = fft of the orbit indicator (all characters)"""
        out=np.zeros((len(orbs),self.N),dtype=complex)
        for i,o in enumerate(orbs):
            a=np.zeros(self.N); a[o]=1
            out[i]=np.fft.fftn(a.reshape(self.shape)).ravel()
        return out

class Cap(Exception): pass
TAILMAX=6000

def search(sp, orbs, allowed, sq_target, sum_targets, n0, mu, cap=10**7, limit=None, oddmax=None, needodd=False):
    """allowed[i]: tuple of values for orbit i. Returns list of vectors (np int arrays over sp.pts)."""
    no=len(orbs); size=[len(o) for o in orbs]
    order=sorted(range(no), key=lambda i:(-size[i], i))
    F=sp.chartab(orbs)
    nontriv=np.ones(sp.N,dtype=bool); nontriv[0]=True
    # index 0 of the fft is the trivial character
    tgt=math.sqrt(n0-mu) if n0-mu>=0 else None
    vmax=[max(abs(v) for v in allowed[i]) for i in range(no)]
    # suffix bounds
    absF=np.abs(F)
    R=np.zeros((no+1,sp.N)); Q=np.zeros((no+1,sp.N))
    sqmin=[0]*(no+1); sqmax=[0]*(no+1); smax=[0]*(no+1)
    for j in range(no-1,-1,-1):
        i=order[j]
        R[j]=R[j+1]+vmax[i]*absF[i]
        Q[j]=Q[j+1]+absF[i]**2/size[i]
        sqmin[j]=sqmin[j+1]+size[i]*min(v*v for v in allowed[i])
        sqmax[j]=sqmax[j+1]+size[i]*max(v*v for v in allowed[i])
        smax[j]=smax[j+1]+size[i]*vmax[i]
    vals=[0]*no; res=[]; nodes=[0]
    sts=set(sum_targets)
    # vectorised tail: the last L orbits (in DFS order) enumerated at once
    L=0; prod=1
    while L<no and prod*len(allowed[order[no-1-L]])<=TAILMAX: prod*=len(allowed[order[no-1-L]]); L+=1
    jt=no-L
    tail_orbs=[order[j] for j in range(jt,no)]
    import itertools as _it
    combos=np.array(list(_it.product(*[allowed[i] for i in tail_orbs])),dtype=np.int64).reshape(-1,L)
    tsz=np.array([size[i] for i in tail_orbs],dtype=np.int64)
    Csq=(combos**2*tsz).sum(axis=1); Csum=(combos*tsz).sum(axis=1); Codd=((combos%2!=0)*tsz).sum(axis=1)
    CF=combos.astype(complex)@F[tail_orbs] if L else np.zeros((1,sp.N),dtype=complex)
    def rec(j, P, sq, tot, oc=0):
        nodes[0]+=1
        if oddmax is not None and oc>oddmax: return
        if nodes[0]>cap: raise Cap()
        if limit and len(res)>=limit: return
        rem=sq_target-sq
        if rem<sqmin[j] or rem>sqmax[j]: return
        if all(abs(st-tot)>smax[j] for st in sts): return
        if j==jt and L>0:
            if tgt is not None:
                a=np.abs(P[1:]); r=np.minimum(R[j][1:], math.sqrt(rem)*np.sqrt(Q[j][1:]))
                if np.any(a-r>tgt+1e-7) or np.any(a+r<tgt-1e-7): return
            m=(Csq==rem)&np.isin(tot+Csum,list(sts))
            if oddmax is not None: m&=(oc+Codd<=oddmax)
            if needodd: m&=(oc+Codd>0)
            idx=np.nonzero(m)[0]
            if len(idx)==0: return
            if tgt is not None:
                PP=P[None,:]+CF[idx]
                ok=np.all(np.abs(np.abs(PP[:,1:])**2-(n0-mu))<1e-6,axis=1)
                idx=idx[ok]
            for c in idx:
                X=np.zeros(sp.N,dtype=np.int64)
                for i in range(no):
                    if i not in tail_set: X[orbs[i]]=vals[i]
                for q,i in enumerate(tail_orbs): X[orbs[i]]=combos[c,q]
                A=sp.autocorr(X)
                if A[0]==n0 and np.all(A[1:]==mu): res.append(X)
            return
        if j==no:
            if rem==0 and tot in sts and (oc>0 or not needodd):
                X=np.zeros(sp.N,dtype=np.int64)
                for i in range(no): X[orbs[i]]=vals[i]
                A=sp.autocorr(X)
                if A[0]==n0 and np.all(A[1:]==mu): res.append(X)
            return
        if tgt is not None:
            a=np.abs(P[1:]); r=np.minimum(R[j][1:], math.sqrt(rem)*np.sqrt(Q[j][1:]))
            if np.any(a-r>tgt+1e-7) or np.any(a+r<tgt-1e-7): return
        i=order[j]; m=size[i]
        for v in allowed[i]:
            c=m*v*v
            if sq+c>sq_target: continue
            vals[i]=v
            rec(j+1, P+v*F[i] if v else P, sq+c, tot+m*v, oc+(m if v%2 else 0))
        vals[i]=0
    tail_set=set(tail_orbs)
    rec(0, np.zeros(sp.N,dtype=complex), 0, 0)
    return res, nodes[0]
