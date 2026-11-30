# Independent check of Polhill 2009 Thm 5.2 / Cor 6.1 at s = 3 (G' = GF(8)^2, 9 spread lines) and s = 4 (GF(16)^2):
# DA..DD built from the grid P_{i,j} of Cor 6.1 (index lists transcribed from p. 277), G = Z4^2 (explicit D0..D2,
# p. 268) or Z2^4 (cosets of the order-5 subgroup of GF(16)*). Checks the unions DA u DB (r = n/2-2) and DA u DD
# (r = n/2+1) are NL_n(r) PDS: |X| = r(n+1) and every nontrivial character value in {r, r-n}.
import numpy as np, itertools, sys
def gf(e, poly):
    def mul(a,b):
        r=0
        while b:
            if b&1: r^=a
            b>>=1; a<<=1
            if a>>e: a^=poly
        return r
    return mul
def spread(e, poly):
    mul=gf(e,poly); q=1<<e
    lines=[[ (0,t) for t in range(q)]]
    for c in range(q): lines.append([(t,mul(t,c)) for t in range(q)])
    return [set(a | (b<<e) for a,b in L) - {0} for L in lines]   # nonzero elements as 2e-bit ints
def grid(s):
    a,b,q1=2**(s-2),2**(s-1),2**s+1
    R=lambda lo,hi: list(range(lo,hi+1))
    P={}
    P[1,1]=R(1,a+1); P[2,1]=R(a+2,b+1); P[3,1]=R(b+2,b+a+1); P[4,1]=R(b+a+2,q1)
    P[1,2]=R(a+2,b+2); P[2,2]=R(b+3,b+a+2); P[3,2]=R(b+a+3,q1)+[1]; P[4,2]=R(2,a+1)
    P[1,3]=R(b+3,b+a+3); P[2,3]=R(b+a+4,q1)+[1,2]; P[3,3]=R(3,a+2); P[4,3]=R(a+3,b+2)
    P[1,4]=R(b+a+4,q1); P[2,4]=R(3,a+1)+[b+2,b+a+3]; P[3,4]=R(a+3,b+1)+[b+a+2,2]; P[4,4]=R(b+3,b+a+1)+[a+2,1]
    for i in range(1,5):
        assert sorted(sum((P[i,j] for j in range(1,5)),[]))==R(1,q1), ("row",i)
        assert sorted(sum((P[j,i] for j in range(1,5)),[]))==R(1,q1), ("col",i)
    return P
def small(kind):
    if kind=="Z4^2":
        D0={(2,0),(0,1),(0,3),(1,1),(3,3)}; D1={(1,0),(3,0),(0,2),(1,3),(3,1)}; D2={(1,2),(3,2),(2,1),(2,3),(2,2)}
        return (4,4),[D0,D1,D2],(0,0)
    mul=gf(4,0b10011); g=2; pw=[1]
    for _ in range(14): pw.append(mul(pw[-1],g))
    Ds=[{tuple((pw[i]>>k)&1 for k in range(4)) for i in range(15) if i%3==c} for c in range(3)]
    return (2,2,2,2),Ds,(0,0,0,0)
def check(kind, s):
    e=s; q=1<<e; poly={3:0b1011,4:0b10011}[e]
    K=spread(e,poly); P=grid(s)
    shp,Ds,z=small(kind)
    bits=lambda x: tuple((x>>k)&1 for k in range(2*e))
    PS={ij: set().union(*[K[k-1] for k in L]) if L else set() for ij,L in P.items()}
    def build(col, plus0):
        X=set()
        for x in PS[1,col]: X.add((z,x))
        for i,D in zip((2,3,4),Ds):
            S=PS[i,col] | ({0} if plus0[i] else set())
            for d in D:
                for x in S: X.add((d,x))
        return X
    DA=build(1,{2:0,3:0,4:0}); DB=build(2,{2:0,3:0,4:0}); DC=build(3,{2:0,3:0,4:0}); DD=build(4,{2:1,3:1,4:1})
    n=2**(s+2)
    def nl(X):
        A=np.zeros(shp+(2,)*(2*e))
        for d,x in X: A[d+bits(x)]=1
        F=np.fft.fftn(A).ravel()
        vals=np.round(F[1:].real).astype(int); assert np.allclose(F.imag,0,atol=1e-6)
        r=len(X)//(n+1)
        return len(X)==r*(n+1) and set(vals)<= {r,r-n}, r, sorted(set(vals))
    allsets=[DA,DB,DC,DD]
    disj=all(not (allsets[i]&allsets[j]) for i in range(4) for j in range(i+1,4))
    cover=len(set().union(*allsets))==n*n-1
    out=[kind,"s=%d n=%d"%(s,n),"disjoint",disj,"cover",cover]
    for name,X in [("DA",DA),("DB",DB),("DD",DD),("DA|DB",DA|DB),("DA|DD",DA|DD)]:
        out.append((name,)+nl(X))
    print(*out); sys.stdout.flush()
for s in (3,4):
    for kind in ("Z2^4","Z4^2"):
        check(kind,s)
