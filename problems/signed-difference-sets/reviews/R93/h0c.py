"""H0 probe with the orbit-union odd branch (z2row2.odd_branch2). Usage: h0c.py cap N or V1,V2 ..."""
import sys, json, math, time
from eng import Space, mult_group, Cap
from z2row2 import odd_branch2
from h0 import params
cap=int(float(sys.argv[1]))
for a in sys.argv[2:]:
    Vf=[int(x) for x in a.split(',')]; sp=Space(Vf)
    for (v,k,lam,n,s) in params(sp.N):
        if s>k: continue
        MV=mult_group(n,Vf); t0=time.time(); rec=dict(V=Vf,par=(v,k,lam),MV=len(MV))
        try: rec.update(odd_branch2(sp,n,k,lam,s,MV,cap))
        except Cap: rec['odd']='cap'
        except MemoryError: rec['odd']='mem'
        rec['sec']=round(time.time()-t0,1); print(json.dumps(rec),flush=True)
