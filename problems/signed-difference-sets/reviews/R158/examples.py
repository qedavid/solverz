# Independent check of the explicit sets of Section 7 and a few examples (R158).
import itertools
def check(G, D):
    # G: tuple of moduli; D: dict elem->+-1
    els = list(itertools.product(*[range(m) for m in G]))
    add = lambda x,y: tuple((a+b)%m for a,b,m in zip(x,y,G))
    k = sum(1 for x in els if D.get(x,0)!=0)
    vals = set()
    for g in els:
        if all(c==0 for c in g): continue
        vals.add(sum(D.get(x,0)*D.get(add(x,g),0) for x in els))
    s = sum(D.values())
    return len(els), k, vals, s
def mult(G, D, t):
    return {tuple((t*a)%m for a,m in zip(x,G)):c for x,c in D.items()}
def is_mult_up_to_sign(G, D, t):
    Dt = mult(G,D,t)
    els = list(itertools.product(*[range(m) for m in G]))
    for g in els:
        sh = {tuple((a+b)%m for a,b,m in zip(x,g,G)):c for x,c in D.items()}
        if sh == Dt or {x:-c for x,c in sh.items()} == Dt: return True
    return False
# Prop 7.4(a)
plus = {0:[10,12,13,20,27,40,41,45],1:[3,12,17,26,27,41],2:[20,31,38,40,41,47],3:[3,7,13,14,19,20,21,24,26,33,42,47],
        4:[5,12,17,20,24,27,31,45],5:[5,7,13,17,21,28,35,38,40,41],6:[5,10,13,14,17,27,28,33,35,42]}
minus = {0:[5,6,7,14,17,28,34,48],1:[14,21,24,33,35,48],2:[17,21,26,28,34,42],3:[5,12,17,40,48],4:[3,6,7,10,35,38,40,42],
         5:[6,12,31],6:[34,45,47]}
D = {}
for i in range(7):
    for j in plus[i]: D[(i,j)] = 1
    for j in minus[i]: D[(i,j)] = -1
print('7.4a', check((7,49),D), 'mult2?', is_mult_up_to_sign((7,49),D,2))
# 7.4(b)
A = {1:1,2:1,4:1,0:-1}; B = {0:1,1:1,3:1,4:1,5:1,10:1,2:-1,7:-1,9:-1}
D = {(i,j):A[i]*B[j] for i in A for j in B}
print('7.4b', check((7,13),D), [is_mult_up_to_sign((7,13),D,t) for t in (2,3)])
def orbit(u,x,v):
    o=set(); y=x%v
    while y not in o: o.add(y); y=(y*u)%v
    return o
def orbset(v,u,P,N):
    D={}
    for x in P:
        for y in orbit(u,x,v): D[(y,)]=1
    for x in N:
        for y in orbit(u,x,v):
            assert (y,) not in D; D[(y,)]=-1
    return D
D = orbset(285,17,[0,1,6,10,13,15,95,133],[5,7,19,30,57])
print('7.5', check((285,),D), [is_mult_up_to_sign((285,),D,t) for t in (7,2)])
D = orbset(217,38,[0,6,12,21,31],[3])
print('7.6', check((217,),D), [is_mult_up_to_sign((217,),D,t) for t in (5,2)])
E=[0,1,4,6]; D={(x,):(1-2*(x in E)) for x in range(13)}
print('Johnson G-2E', check((13,),D), is_mult_up_to_sign((13,),D,2))
P=[(0,0),(1,4),(2,1),(3,0),(3,1),(3,3),(4,1),(4,3),(4,4)]; N=[(2,3),(2,4),(4,2)]
D={x:1 for x in P}; D.update({x:-1 for x in N})
print('Ex10.1', check((5,5),D))
rows=[(-1,-1,1),(-1,-1,1),(1,1,0)]
D={(i,j):rows[i][j] for i in range(3) for j in range(3) if rows[i][j]}
print('Ex4.x (9,8,-1)', check((3,3),D))
