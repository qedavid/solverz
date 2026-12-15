"""Faster odd branch (refuter G456): S runs over all unions of M_V-orbits with 0 < |S| <= min(n, v-k), 4 | |S| and
1_S 1_S* even everywhere (brute force over orbit subsets, no Fourier/skeleton code); for each, all M_V-fixed W odd
exactly on S (+-1 there, 0/+-2 elsewhere), WW* = n, sum +r; then X0 and the join as in z2row.odd_branch."""
import sys, math, json, time, ast
import numpy as np
from eng import Space, mult_group, search, Cap
from z2row import even_branch
def odd_supports(sp, orbs, B, cap=3_000_000):
    size=[len(o) for o in orbs]; no=len(orbs); out=[]; cnt=[0]
    order=sorted(range(no),key=lambda i:-size[i])
    def rec(j, tot, chosen):
        cnt[0]+=1
        if cnt[0]>cap: raise Cap()
        if j==no:
            if tot>0 and tot%4==0:
                v=np.zeros(sp.N); 
                for i in chosen: v[orbs[i]]=1
                if not (sp.autocorr(v)%2).any(): out.append(list(chosen))
            return
        i=order[j]
        rec(j+1,tot,chosen)
        if tot+size[i]<=B: chosen.append(i); rec(j+1,tot+size[i],chosen); chosen.pop()
    rec(0,0,[])
    return out
def odd_branch2(sp,n,k,lam,s,MV,cap):
    r=math.isqrt(n); v=2*sp.N; B=min(n,v-k)
    orbs,lab=sp.orbits(MV)
    Ss=odd_supports(sp,orbs,B)
    odd=[]; wn=0
    for S in Ss:
        Sset=set(S)
        allowed=[(1,-1) if i in Sset else (0,2,-2) for i in range(len(orbs))]
        Ws,nd=search(sp,orbs,allowed,n,{r},n,0,cap=cap); wn+=nd; odd+=Ws
    out=dict(S=len(Ss),oddW=len(odd),wnodes=wn,a=sorted(int((np.abs(W)==1).sum()) for W in odd))
    joins=0; xc=0; xn=0
    for W in odd:
        S=(np.abs(W)==1); Sidx=set(np.nonzero(S)[0].tolist())
        for g in sp.pts:
            Sg=set(sp.idx[sp.add(sp.pts[i],g)] for i in Sidx)
            if any(sp.idx[sp.mul(t,sp.pts[i])] not in Sg for t in MV for i in Sg): continue
            allowed=[]; ok=True
            for o in orbs:
                ins=[i in Sg for i in o]
                if all(ins): allowed.append((1,-1))
                elif not any(ins): allowed.append((0,2,-2))
                else: ok=False; break
            if not ok: continue
            Xs,nd=search(sp,orbs,allowed,n+2*lam,{s,-s},n+2*lam,2*lam,cap=cap); xn+=nd; xc+=len(Xs)
            for X in Xs:
                X0=np.array([X[sp.idx[sp.add(p,g)]] for p in sp.pts],dtype=np.int64)
                if np.any((np.abs(W)==2)&(X0!=0)) or np.any((np.abs(X0)==2)&(W!=0)): continue
                joins+=1
    out.update(X0=xc,xnodes=xn,joins=joins)
    return out
if __name__=='__main__':
    cap=int(float(sys.argv[1]))
    rows=[l.rstrip('\n').split('\t') for l in open('../../ideator/g456w/z2_verdict.tsv')][1:]
    for r in rows:
        if r[0] not in sys.argv[2:]: continue
        v,k,lam=ast.literal_eval(r[2]); grp=ast.literal_eval(r[3]); Vf=[]
        for g in grp:
            while g%2==0: g//=2
            if g>1: Vf.append(g)
        sp=Space(Vf); n=k-lam; s=math.isqrt(k+lam*(v-1)); MV=mult_group(n,Vf)
        rec=dict(id=r[0],V=Vf,MV=len(MV)); t0=time.time()
        try: rec.update(odd_branch2(sp,n,k,lam,s,MV,cap))
        except Cap: rec['odd']='cap'
        try: rec.update(even_branch(sp,n,k,lam,s,cap))
        except Cap: rec['even']='cap'
        rec['sec']=round(time.time()-t0,1); rec['ideator']=r[6:9]
        print(json.dumps(rec),flush=True)
