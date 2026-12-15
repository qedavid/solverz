"""U = Z_2 rows, both branches, independent of the ideator's code. Usage: z2row.py v k lam V1,V2,... [cap]"""
import sys, math, json, time
import numpy as np
from eng import Space, mult_group, search, Cap

def odd_branch(sp, n, lam, s, MV, cap):
    r=math.isqrt(n)
    orbs,lab=sp.orbits(MV)
    Ws,nodes=search(sp, orbs, [(0,1,-1,2,-2)]*len(orbs), n, {r}, n, 0, cap=cap)
    odd=[W for W in Ws if (np.abs(W)==1).any()]
    out=dict(W=len(Ws), oddW=len(odd), wnodes=nodes, a=sorted(int((np.abs(W)==1).sum()) for W in odd))
    sets=[]; xn=0; xcount=0
    for W in odd:
        S=(np.abs(W)==1)
        Sidx=set(np.nonzero(S)[0].tolist())
        # translates S+g that are M_V-invariant
        for g in sp.pts:
            Sg=set(sp.idx[sp.add(sp.pts[i],g)] for i in Sidx)
            if any(sp.idx[sp.mul(t,sp.pts[i])] not in Sg for t in MV for i in Sg): continue
            allowed=[]
            ok=True
            for o in orbs:
                ins=[i in Sg for i in o]
                if all(ins): allowed.append((1,-1))
                elif not any(ins): allowed.append((0,2,-2))
                else: ok=False; break
            if not ok: continue
            Xs,nd=search(sp, orbs, allowed, n+2*lam, {s,-s}, n+2*lam, 2*lam, cap=cap)
            xn+=nd; xcount+=len(Xs)
            for X in Xs:
                # X(x) centred so its odd support is S+g; the true X0(x) = X(x+g) has odd support S
                X0=np.zeros(sp.N,dtype=np.int64)
                for i,p in enumerate(sp.pts): X0[i]=X[sp.idx[sp.add(p,g)]]
                assert np.array_equal(X0%2==1, S)
                if np.any((np.abs(W)==2)&(X0!=0)) or np.any((np.abs(X0)==2)&(W!=0)): continue
                D0=(X0+W)//2; D1=(X0-W)//2
                sets.append((D0,D1))
    out.update(X0=xcount, xnodes=xn, joins=len(sets))
    return out, sets

def even_branch(sp, n, k, lam, s, cap):
    r=math.isqrt(n)
    if n%4 or (k+lam)%4 or lam%2 or s%2: return dict(even='dead:parity')
    if 2*s>k+lam: return dict(even='dead:arith')
    M2=mult_group(n//4, sp.Vf)
    orbs,lab=sp.orbits(M2)
    Ts,tn=search(sp, orbs, [(0,1,-1)]*len(orbs), n//4, {r//2}, n//4, 0, cap=cap)
    out=dict(M2=len(M2), T=len(Ts), tnodes=tn)
    if not Ts: out['even']='dead:noT'; return out
    kz=(k+lam)//4
    Zs,zn=search(sp, orbs, [(0,1,-1)]*len(orbs), kz, {s//2}, kz, lam//2, cap=cap)
    out.update(Z=len(Zs), znodes=zn)
    if not Zs: out['even']='dead:noZ'; return out
    hits=0
    for Z in Zs:
        zs=set(np.nonzero(Z)[0].tolist())
        for T in Ts:
            ts=[sp.pts[i] for i in np.nonzero(T)[0]]
            for c in sp.pts:
                if not any(sp.idx[sp.add(p,c)] in zs for p in ts): hits+=1
    out['even']='SET' if hits else 'dead:overlap'; out['disjoint']=hits
    return out

def run(v,k,lam,Vf,cap=10**7):
    sp=Space(Vf); n=k-lam; N=sp.N
    assert 2*N==v
    s=math.isqrt(k+lam*(v-1)); assert s*s==k+lam*(v-1)
    r=math.isqrt(n); assert r*r==n
    MV=mult_group(n,Vf)
    res=dict(par=(v,k,lam),V=Vf,n=n,s=s,MV=len(MV))
    t0=time.time()
    try:
        o,sets=odd_branch(sp,n,lam,s,MV,cap); res.update(o)
    except Cap: res['odd']='cap'
    try: res.update(even_branch(sp,n,k,lam,s,cap))
    except Cap: res['even']='cap'
    res['sec']=round(time.time()-t0,1)
    return res

if __name__=='__main__':
    v,k,lam=map(int,sys.argv[1:4]); Vf=[int(x) for x in sys.argv[4].split(',')]
    cap=int(float(sys.argv[5])) if len(sys.argv)>5 else 10**7
    print(json.dumps(run(v,k,lam,Vf,cap)),flush=True)
