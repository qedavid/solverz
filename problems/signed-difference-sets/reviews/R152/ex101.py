# R152: Example 10.1, the (25,12,1) set in Z5xZ5: check it, s, and 'up to an affine map a signed union of four
# cyclotomic classes of order 8 in GF(25)'.
import itertools
P=[(0,0),(1,4),(2,1),(3,0),(3,1),(3,3),(4,1),(4,3),(4,4)]; M=[(2,3),(2,4),(4,2)]
D={x:1 for x in P}; D.update({x:-1 for x in M})
G=[(a,b) for a in range(5) for b in range(5)]
add=lambda x,y:((x[0]+y[0])%5,(x[1]+y[1])%5)
vals=set()
for g in G:
    if g==(0,0): continue
    vals.add(sum(D.get(x,0)*D.get(add(x,g),0) for x in G))
print('k',len(D),'lambda values',vals,'s',sum(D.values()))
# GF(25) = GF(5)[i]/(i^2 - 2) (2 is a non-residue mod 5); element (a,b) = a + b*i
def mul(x,y): return ((x[0]*y[0]+2*x[1]*y[1])%5,(x[0]*y[1]+x[1]*y[0])%5)
def pw(x,e):
    r=(1,0)
    for _ in range(e): r=mul(r,x)
    return r
nz=[x for x in G if x!=(0,0)]
gen=next(x for x in nz if len({pw(x,e) for e in range(1,25)})==24)
log={pw(gen,e):e for e in range(24)}
cls=lambda x: log[x]%8
# affine maps: x -> A x + b, A in GL(2,5) (any additive automorphism), b in G
def aff(A,b,x): return ((A[0]*x[0]+A[1]*x[1]+b[0])%5,(A[2]*x[0]+A[3]*x[1]+b[1])%5)
hits=0; ex=None
for A in itertools.product(range(5),repeat=4):
    if (A[0]*A[3]-A[1]*A[2])%5==0: continue
    for b in G:
        img={aff(A,b,x):c for x,c in D.items()}
        if (0,0) in img: continue
        # every class of order 8 fully inside with one sign, or disjoint
        ok=True; used={}
        for y,c in img.items():
            j=cls(y)
            if used.setdefault(j,c)!=c: ok=False;break
        if not ok: continue
        if all(sum(1 for y in img if cls(y)==j)==3 for j in used) and len(used)==4:
            hits+=1; ex=ex or (A,b,used)
print('affine images that are signed unions of 4 classes of order 8:',hits,ex)
