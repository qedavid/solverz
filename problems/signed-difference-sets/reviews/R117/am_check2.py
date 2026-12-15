# Group-invariant weighing matrices W(G, m^2) (lambda = 0) symmetric up to translation and sign,
# D(-x-g) = eps D(x); report cases with v/m odd (Ang-Ma Thm 2.5 gives 2m | v when g = 0, eps = +1).
import itertools, sys
def groups(v):
    # abelian groups of order v as tuples of cyclic orders (small v only)
    out=[]
    def parts(n, mx):
        if n==1: yield (); return
        for d in range(min(n,mx),1,-1):
            if n%d==0:
                for r in parts(n//d,d): yield (d,)+r
    for p in parts(v, v):
        # keep only invariant-factor-free duplicates crudely: dedupe via element-order multiset
        out.append(p)
    return out
def elems(t): return list(itertools.product(*[range(c) for c in t]))
def run(t, m):
    E=elems(t); v=len(E); idx={e:i for i,e in enumerate(E)}
    add=lambda a,b: tuple((x+y)%c for x,y,c in zip(a,b,t))
    neg=lambda a: tuple((-x)%c for x,c in zip(a,t))
    hits=[]; global allw; allw=[]
    for S in itertools.combinations(range(v), m*m):
        for signs in itertools.product((1,-1), repeat=m*m-1):
            D=[0]*v; D[S[0]]=1
            for s,i in zip(signs,S[1:]): D[i]=s
            ok=True
            for h in E[1:]:
                if sum(D[i]*D[idx[add(E[i],h)]] for i in S)!=0: ok=False; break
            if not ok: continue
            allw.append(1)
            for g in E:
                for eps in (1,-1):
                    if all(D[idx[add(neg(E[i]),neg(g))]]==eps*D[i] for i in range(v)):
                        hits.append((tuple(D),g,eps))
    return hits
for v,m in [(4,2),(8,2),(12,2),(6,2),(10,2),(14,2),(18,2)]:
    for t in groups(v):
        h=run(t,m)
        odd = (v//m)%2==1
        print(v,m,t,"W count",len(allw),"symmetric-up-to-translation examples:",len(h),"v/m odd:",odd, h[:1])
        sys.stdout.flush()
