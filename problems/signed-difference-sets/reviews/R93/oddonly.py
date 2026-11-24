"""Odd branch only (z2row2.odd_branch2) for one row: oddonly.py cap v k lam V1,V2"""
import sys, json, math, time
from eng import Space, mult_group, Cap
import z2row2
cap=int(float(sys.argv[1])); v,k,lam=map(int,sys.argv[2:5]); Vf=[int(x) for x in sys.argv[5].split(',')]
sp=Space(Vf); n=k-lam; s=math.isqrt(k+lam*(v-1)); MV=mult_group(n,Vf); t0=time.time(); rec=dict(par=(v,k,lam),V=Vf,MV=len(MV))
_os=z2row2.odd_supports
z2row2.odd_supports=lambda sp,orbs,B: _os(sp,orbs,B,cap=int(float(sys.argv[6])) if len(sys.argv)>6 else 3_000_000)
try: rec.update(z2row2.odd_branch2(sp,n,k,lam,s,MV,cap))
except Cap: rec['odd']='cap'
rec['sec']=round(time.time()-t0,1); print(json.dumps(rec),flush=True)
