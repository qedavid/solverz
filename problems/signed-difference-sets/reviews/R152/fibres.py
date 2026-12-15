# R152: Problem 2 (Lander at p = 2): do stored sets with lambda > 0 in Z2 x V (|V| odd, n even, gcd(n,|V|) = 1) have
# fibres {(0,x),(1,x)} of even weight? Object files: header 'C<v> (v,k,lam)' then 'x sign' lines (cyclic Z_v).
import sys
for f in sys.argv[1:]:
    lines=open(f,encoding='utf-8').read().split('\n'); head=lines[0]
    D={}
    for ln in lines[1:]:
        p=ln.split()
        if len(p)==2: D[int(p[0])]=1 if p[1]=='+' else -1
    v=int(head.split()[0][1:]); w=v//2
    # Z_v = Z2 x Z_w by CRT: x -> (x mod 2, x mod w); fibre of y in Z_w = {x : x = y mod w}
    vals=set()
    for g in range(1,v): vals.add(sum(D.get(x,0)*D.get((x+g)%v,0) for x in range(v)))
    odd=[y for y in range(w) if sum(1 for x in D if x%w==y)%2]
    print(f,head,'k',len(D),'lambda',vals,'odd fibres',len(odd),'of',w)
