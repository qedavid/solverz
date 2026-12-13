"""Recompute the numerical examples of Sections 2-4 (Examples 3.x, 4.x) and Example 4.x (9,8,-1)."""
import cmath, math, itertools
from sds import *
from math import isqrt

def sq(x): r = isqrt(x) if x >= 0 else -1; return r if r * r == x else None

# Example parity (47,41,20)
v,k,l=47,41,20; n=k-l; print('(47,41,20): n',n,'s^2',k+l*(v-1),'d',v-k,'d(d-1)',(v-k)*(v-k-1))
# Example complement (54,52,16)
v,k,l=54,52,16; s=sq(k+l*(v-1)); km=(k-s)//2; mu=v-2*s+l
print('(54,52,16): s',s,'k-',km,'mu1',mu,'lhs',km*(km-1),'rhs',(v-1)*(mu//4))
# Example halving (72,48,12) -> (36,15,6)
print('(72,48,12): n',48-12,'halved',(72//2,(48+12)//4,12//2), '2^3 mod 9',pow(2,3,9))
# Example sylow (112,84,20)
print('(112,84,20): n',84-20,'s^2',84+20*111, sq(84+20*111))
# Example cube
for (v,k,l,x,y,r) in [(243,45,2,7,1,5),(81,20,1,5,2,4)]:
    n=k-l; w=0; t=x*y*(x-y)
    while t%3==0: t//=3; w+=1
    print((v,k,l),'n',n,'x^2-xy+y^2',x*x-x*y+y*y,'w',w,'r',r,'bound',2*w+1,'s^2',k+l*(v-1),sq(k+l*(v-1)))
for (q,x,y,r) in [(7,3,1,3),(61,9,4,5)]:
    t=x*y*(x-y); w=0
    while t%3==0: t//=3; w+=1
    print('Paley GF(3^%d): n'%r,q,x*x-x*y+y*y,'w',w,'2w+1',2*w+1)
# CW(195,100) Theorem: self-conjugacy checks
def selfconj(p,e):
    ep=e
    while ep%p==0: ep//=p
    if ep<=2: return True
    return any(pow(p,f,ep)==ep-1 for f in range(1,ep+1))
print('5 sc mod 13',selfconj(5,13),'2 sc mod 65',selfconj(2,65),'5 sc mod 195',selfconj(5,195),'2 sc mod 195',selfconj(2,195))

# Example (9,8,-1) in Z3^2
mods=(3,3)
rows=[(-1,-1,1),(-1,-1,1),(1,1,0)]
D={(i,j):rows[i][j] for i in range(3) for j in range(3) if rows[i][j]}
print('(9,8,-1) params',sds_params(D,mods))
w=cmath.exp(2j*math.pi/3)
vals=[]
for a,b in elements(mods):
    if (a,b)==(0,0): continue
    z=sum(c*w**(a*x+b*y) for (x,y),c in D.items())
    vals.append((a,b,round(abs(z)**2,6), [i for i in range(3) for sg in (1,-1) if abs(z-sg*3*w**i)<1e-9]))
print('character values |chi|^2 and the index i with chi=+-3w^i:',vals)
for g in [(0,1),(1,0),(1,1),(1,2)]:
    bad=[]
    for sh in elements(mods):
        C=coset(g,sh,mods); cs={D.get(x,0)%3 for x in C}
        bad.append(len(cs)>1)
    print('subgroup',g,'every coset has non-congruent coefficients:',all(bad))
E=lin((1,coset((0,1),(2,0),mods)),(1,coset((1,0),(0,2),mods)),(-1,coset((1,1),(2,2),mods)),(-1,coset((1,2),(2,2),mods)))
print('decomposition equals D:',E==D)

# lattice claim: elements of Z[Z3^2] with all nontrivial character values divisible by 3
# vs Z-span of cosets of subgroups of order 3. Compare via Smith normal form determinants (both full rank).
G=elements(mods)
cos=[]
for g in [(0,1),(1,0),(1,1),(1,2)]:
    for sh in G:
        C=coset(g,sh,mods); vec=tuple(C.get(x,0) for x in G)
        if vec not in cos: cos.append(vec)
# both lattices contain 3Z^9 (3[0] = sum of the four subgroups - G), so compare them modulo 3.
# lattice L: z with chi(z) == 0 mod 3 in Z[w] for all nontrivial chi. 3 = -w^2 (1-w)^2, so need v_{1-w}(chi(z))>=2.
# Count z mod 3Z^9 (L contains 3Z^9) satisfying the condition: brute force 3^9 = 19683 vectors.
def in_L(z):
    for a,b in G:
        if (a,b)==(0,0): continue
        # chi(z) = sum z_x w^{ax+by}; reduce to A + B w with integers
        A=B=0
        for (x,y),c in zip(G,z):
            e=(a*x+b*y)%3
            if e==0: A+=c
            elif e==1: B+=c
            else: A-=c; B-=c   # w^2 = -1-w
        if A%3 or B%3: return False
    return True
cntL=sum(1 for z in itertools.product(range(3),repeat=9) if in_L(z))
# coset lattice mod 3
span=set()
basis=[tuple(c%3 for c in v) for v in cos]
span={tuple([0]*9)}
for bvec in basis:
    span|={tuple((a+t*b)%3 for a,b in zip(s0,bvec)) for s0 in span for t in range(3)}
print('|L/3Z^9| =',cntL,' |cosetspan mod 3| =',len(span), ' cosets lie in L:',all(in_L(v) for v in cos))
