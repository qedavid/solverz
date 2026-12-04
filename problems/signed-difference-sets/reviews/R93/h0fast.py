"""H0 probe, capped cases, with z2row2.odd_branch2 (orbit-union supports). Usage: h0fast.py cap 'V;v;k;lam' ..."""
import sys, json, math, time
from eng import Space, mult_group, Cap
from z2row2 import odd_branch2
cap=int(float(sys.argv[1]))
for a in sys.argv[2:]:
    Vs,v,k,lam=a.split(';'); Vf=[int(x) for x in Vs.split(',')]; v,k,lam=int(v),int(k),int(lam)
    sp=Space(Vf); n=k-lam; s=math.isqrt(k+lam*(v-1)); MV=mult_group(n,Vf); t0=time.time()
    rec=dict(V=Vf,par=(v,k,lam),MV=len(MV))
    try: rec.update(odd_branch2(sp,n,k,lam,s,MV,cap))
    except Cap: rec['odd']='cap'
    rec['sec']=round(time.time()-t0,1); print(json.dumps(rec),flush=True)
