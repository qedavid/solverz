"""Validate eng.search against brute force (no multipliers) on small V."""
import itertools, math, numpy as np
from eng import Space, search
def brute(Vf, n0, mu, vals, sums):
    sp=Space(Vf); N=sp.N; out=[]
    for X in itertools.product(vals, repeat=N):
        X=np.array(X)
        if X.sum() not in sums or (X*X).sum()!=n0: continue
        A=sp.autocorr(X)
        if A[0]==n0 and np.all(A[1:]==mu): out.append(tuple(X))
    return sorted(out)
if __name__=="__main__":
 for Vf,n0,mu,vals,sums in (([7],4,0,(0,1,-1,2,-2),{2}),([7],16,0,(0,1,-1,2,-2),{4}),([9],4,0,(0,1,-1,2,-2),{2}),
                            ([3,3],4,0,(0,1,-1,2,-2),{2}),([7],4,1,(0,1,-1),{3,-3}),([9],12,4,(0,1,-1,2,-2),{6,-6}),([3,3],16,4,(0,1,-1,2,-2),{6,-6})):
     if math.prod(Vf)>7 and len(vals)==5 and n0>4:
         pass
     sp=Space(Vf); orbs,lab=sp.orbits([1])
     a,_=search(sp,orbs,[vals]*len(orbs),n0,sums,n0,mu)
     a=sorted(tuple(x) for x in a)
     b=brute(Vf,n0,mu,vals,sums)
     print(Vf,n0,mu,len(a),len(b),a==b)
