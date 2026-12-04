"""Even branch only (positive controls): z2row.even_branch on given rows."""
import sys, math, json
from eng import Space
from z2row import even_branch
for v,k,lam,Vf in ((126,96,32,[63]),(182,38,2,[91]),(42,18,2,[21]),(126,94,30,[63])):
    sp=Space(Vf); s=math.isqrt(k+lam*(v-1))
    print((v,k,lam),Vf,json.dumps(even_branch(sp,k-lam,k,lam,s,10**7)),flush=True)
