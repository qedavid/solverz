"""Odd branch with the ideator's skeleton (skel.py, validated in F2) as the list of supports S, and this review's own
W / X0 / join code. Usage: skelrow.py cap v k lam V1,V2"""
import sys, json, math, time
import numpy as np
sys.path.insert(0,'../../ideator/g456w')
from skel import skeleton
from eng import Space, mult_group, search, Cap
import z2row2
cap=int(float(sys.argv[1])); v,k,lam=map(int,sys.argv[2:5]); Vf=[int(x) for x in sys.argv[5].split(',')]
sp=Space(Vf); n=k-lam; s=math.isqrt(k+lam*(v-1)); MV=mult_group(n,Vf); B=min(n,v-k); r=math.isqrt(n)
t0=time.time(); info,res=skeleton(Vf,n,B,cap=3_000_000)
rec=dict(par=(v,k,lam),V=Vf,MV=len(MV),B=B,skel=info.get('cands'))
if res is None: rec['odd']='noskel'; print(json.dumps(rec)); sys.exit()
allv,wt,pts=res; assert [tuple(p) for p in pts]==sp.pts
orbs,lab=sp.orbits(MV)
cand=[i for i in range(allv.shape[0]) if 0<wt[i]<=B and wt[i]%4==0]
odd=[]; wn=0
for i in cand:
    S=set(np.nonzero(allv[i])[0].tolist())
    allowed=[]
    for o in orbs:
        ins=[p in S for p in o]
        assert all(ins) or not any(ins)
        allowed.append((1,-1) if ins[0] else (0,2,-2))
    Ws,nd=search(sp,orbs,allowed,n,{r},n,0,cap=cap); wn+=nd; odd+=Ws
rec.update(S=len(cand),oddW=len(odd),wnodes=wn)
# reuse the X0/join part of z2row2 by feeding the found W through odd_branch2's second half
z2row2.odd_supports=lambda sp_,orbs_,B_: []
rest=z2row2.odd_branch2.__code__
xc=0; joins=0
for W in odd:
    Sg0=(np.abs(W)==1)
    # same procedure as z2row2: translates, X0 search, join
    Sidx=set(np.nonzero(Sg0)[0].tolist())
    for g in sp.pts:
        Sg=set(sp.idx[sp.add(sp.pts[i],g)] for i in Sidx)
        if any(sp.idx[sp.mul(t,sp.pts[i])] not in Sg for t in MV for i in Sg): continue
        al=[]; ok=True
        for o in orbs:
            ins=[i in Sg for i in o]
            if all(ins): al.append((1,-1))
            elif not any(ins): al.append((0,2,-2))
            else: ok=False; break
        if not ok: continue
        Xs,_=search(sp,orbs,al,n+2*lam,{s,-s},n+2*lam,2*lam,cap=cap); xc+=len(Xs)
        for X in Xs:
            X0=np.array([X[sp.idx[sp.add(p,g)]] for p in sp.pts],dtype=np.int64)
            if np.any((np.abs(W)==2)&(X0!=0)) or np.any((np.abs(X0)==2)&(W!=0)): continue
            joins+=1
rec.update(X0=xc,joins=joins,sec=round(time.time()-t0,1)); print(json.dumps(rec),flush=True)
