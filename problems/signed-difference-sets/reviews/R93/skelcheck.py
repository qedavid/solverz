"""A3 test: every odd W found by the independent engine has its odd support in the ideator's skeleton list (skel.py)."""
import sys, math, json
import numpy as np
sys.path.insert(0,'../../ideator/g456w')
from skel import skeleton
from eng import Space, mult_group, search
for n,Vf in ((16,[21]),(4,[7]),(16,[15]),(64,[63]),(64,[3,21]),(16,[35]),(64,[45]),(64,[3,15]),(64,[93]),(64,[105]),(64,[189])):
    sp=Space(Vf); MV=mult_group(n,Vf); orbs,lab=sp.orbits(MV); r=math.isqrt(n)
    Ws,_=search(sp,orbs,[(0,1,-1,2,-2)]*len(orbs),n,{r},n,0,cap=5*10**7)
    odd=[W for W in Ws if (np.abs(W)==1).any()]
    info,res=skeleton(Vf,n,10**9,cap=3_000_000)
    if res is None: print(n,Vf,'skeleton not enumerated',info); continue
    allv,wt,pts=res
    assert [tuple(p) for p in pts]==sp.pts
    sk=set(allv[i].tobytes() for i in range(allv.shape[0]))
    miss=sum(1 for W in odd if (np.abs(W)==1).astype(np.uint8).tobytes() not in sk)
    print(n,Vf,'|M_V|',len(MV),'W',len(Ws),'odd W',len(odd),'skeleton words',allv.shape[0],'odd supports outside skeleton',miss,flush=True)
