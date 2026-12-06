# R152: Table 6 sets recomputed. Paley sets with zero (QR - [0], p = 3 mod 4 prime: cyclic rows), HCG Prop 5.5(2) at q = 421,
# HCG Thm 4.1 at m = 2 with x1 = 0 and the printed Example 4.2 (x1 = (1,0)); a DFT check of D D^(-1) = n + lam G.
import numpy as np, itertools
def check_cyclic(D, v):
    a=np.zeros(v); 
    for x,c in D.items(): a[x%v]+=c
    if not set(np.unique(a)) <= {-1,0,1}: return 'not signed'
    f=np.fft.fft(a); ac=np.rint(np.fft.ifft(f*np.conj(f)).real).astype(int)
    return int(np.count_nonzero(a)), sorted(set(ac[1:].tolist()))
def qr(p): return {x*x%p for x in range(1,p)}
for p in [211,223,239,251,263,271,419]:
    D={x:1 for x in qr(p)}; D[0]=-1
    print('Paley with zero',p,check_cyclic(D,p))
p=421
g=next(g for g in range(2,p) if all(pow(g,(p-1)//r,p)!=1 for r in [2,3,5,7]))
C=[{pow(g,4*j+i,p) for j in range(105)} for i in range(4)]
for i,j in [(0,2),(1,3)]:
    k,l=[c for c in range(4) if c not in (i,j)]
    D={x:1 for x in C[k]|C[l]}; D.update({x:-1 for x in C[i]}); D[0]=-1
    print('HCG 5.5(2) q=421 i,j=',i,j,check_cyclic(D,p))
# Z3^5 = G0 x G1 x G1, G0 = F3, G1 = F3^2
G1=list(itertools.product(range(3),repeat=2))
P={(1,1),(2,1),(1,2),(2,2)}; d={x:(1 if x in P else (0 if x==(0,0) else -1)) for x in G1}
def build(x0,x1):
    D={}
    def add(e,c): D[e]=D.get(e,0)+c
    for y in G1: add((x0,(0,0),y),1)
    for y in G1: add((0,y,x1),1)
    for y in G1:
        for z in G1:
            if d[y]*d[z]: add((0,y,z),d[y]*d[z])
    return D
def check_z3_5(D):
    if not set(D.values())<= {-1,0,1}: return 'not signed: coefficients %s'%sorted(set(D.values()))
    a=np.zeros((3,)*5)
    for (x0,y,z),c in D.items(): a[(x0,)+y+z]+=c
    f=np.fft.fftn(a); ac=np.rint(np.fft.ifftn(f*np.conj(f)).real).astype(int)
    vals=set(ac.flatten().tolist())-{int(ac[(0,)*5])}
    return int(np.count_nonzero(a)), int(ac[(0,)*5]), sorted(vals)
print('HCG Thm 4.1 m=2, x0=1, x1=0:',check_z3_5(build(1,(0,0))))
print('HCG Example 4.2, x1=(1,0):',check_z3_5(build(1,(1,0))))
