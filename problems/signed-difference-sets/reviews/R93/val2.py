import math, numpy as np
from val import brute
from eng import Space, search
for Vf,n0,mu,vals,sums in (([7],3,1,(0,1,-1),{3,-3}),([7],4,2,(0,1,-1),{4,-4}),([7],12,4,(0,1,-1,2,-2),{6,-6}),([7],16,8,(0,1,-1,2,-2),{8,-8}),([3,3],5,2,(0,1,-1,2,-2),{5,-5})):
    sp=Space(Vf); orbs,lab=sp.orbits([1])
    a,_=search(sp,orbs,[vals]*len(orbs),n0,sums,n0,mu)
    a=sorted(tuple(x) for x in a); b=brute(Vf,n0,mu,vals,sums)
    print(Vf,n0,mu,len(a),len(b),a==b)
