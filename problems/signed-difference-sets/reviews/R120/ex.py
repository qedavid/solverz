import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
import thm, math
for (v,k,lam,ms,ts) in [(343,99,1,[7,49],[2]),(285,213,17,[285],[2,7]),(217,112,12,[217],[2,5]),(91,36,0,[91],[2,3])]:
    s=math.isqrt(k+lam*(v-1)); beta=lam+min(k,v-s)-s; mu=v-2*s+lam; e=math.lcm(*ms); n=k-lam
    for t in ts:
        M=1
        for q,a in thm.factor(n).items():
            if thm.good(q,t,e): M*=q**max(0,a-thm.vq(v,q))
        print((v,k,lam),'s',s,'t',t,'M_t',M,'beta',beta,'mu',mu)
