"""Angle 2 evenness check: all M_V-fixed (centre 0) integer X on V with |X| <= c, X X* = n, sum +sqrt(n): the channel of
the order-2 character of a cyclic U (|U| = c). Reports how many have an odd entry. Usage: chan.py n c V1,.. [cap]"""
import sys, math, json, time
import numpy as np
from eng import Space, mult_group, search, Cap
n=int(sys.argv[1]); c=int(sys.argv[2]); Vf=[int(x) for x in sys.argv[3].split(',')]
cap=int(float(sys.argv[4])) if len(sys.argv)>4 else 10**7
B=int(sys.argv[5]) if len(sys.argv)>5 else None
sp=Space(Vf); MV=mult_group(n,Vf); orbs,lab=sp.orbits(MV); r=math.isqrt(n); assert r*r==n
vals=tuple([0]+[s*x for x in range(1,c+1) for s in (1,-1)])
t0=time.time()
try:
    Xs,nodes=search(sp,orbs,[vals]*len(orbs),n,{r},n,0,cap=cap,oddmax=B,needodd=B is not None)
    odd=[X for X in Xs if (X%2).any()]
    print(json.dumps(dict(n=n,c=c,V=Vf,MV=len(MV),orbits=len(orbs),X=len(Xs),oddX=len(odd),
        oddsupp=sorted(int((X%2!=0).sum()) for X in odd),maxabs=sorted(set(int(np.abs(X).max()) for X in Xs)),nodes=nodes,sec=round(time.time()-t0,1))))
except Cap: print(json.dumps(dict(n=n,c=c,V=Vf,MV=len(MV),orbits=len(orbs),X='cap')))
