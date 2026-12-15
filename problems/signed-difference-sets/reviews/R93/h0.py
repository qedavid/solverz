"""H0 probe: every SDS on Z_2 x V (|V| odd), lambda > 0, n = r^2 (r even, gcd(r,|V|)=1), with an odd fibre.
Complete for each (V, k, lambda) not capped: W fixed by M_V about 0 (C53/C9), X0 fixed by M_V about its own centre (C10),
join over all translates. Usage: h0.py cap V1,V2,... [V1,...]"""
import sys, math, json, time
import numpy as np
from eng import Space, mult_group, search, Cap
from z2row import odd_branch

def params(N):
    out=[]
    v=2*N
    for r in range(2, 2*N, 2):
        n=r*r
        if math.gcd(r,N)!=1 or n>=v: continue
        for lam in range(2, v, 2):
            k=n+lam
            if k>=v-3: break
            s2=n+lam*v; s=math.isqrt(s2)
            if s*s!=s2: continue
            out.append((v,k,lam,n,s))
    return out

if __name__=='__main__':
    cap=int(float(sys.argv[1]))
    for arg in sys.argv[2:]:
        Vf=[int(x) for x in arg.split(',')]; sp=Space(Vf); N=sp.N
        for (v,k,lam,n,s) in params(N):
            t0=time.time()
            MV=mult_group(n,Vf)
            rec=dict(V=Vf,par=(v,k,lam),n=n,s=s,MV=len(MV))
            try:
                o,sets=odd_branch(sp,n,lam,s,MV,cap); rec.update(o)
                for D0,D1 in sets:
                    D=np.concatenate([D0,D1]); # verify on Z_2 x V
                    G=np.stack([D0.reshape(sp.shape),D1.reshape(sp.shape)])
                    A=np.rint(np.real(np.fft.ifftn(np.abs(np.fft.fftn(G))**2))).astype(int).ravel()
                    rec.setdefault('verified',[]).append((int(np.abs(D).sum()),int(A[0]),int(A[1:].min()),int(A[1:].max())))
                    rec.setdefault('example',D.tolist())
            except Cap: rec['odd']='cap'
            rec['sec']=round(time.time()-t0,1)
            print(json.dumps(rec),flush=True)
