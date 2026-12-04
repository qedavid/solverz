"""Independent SDS checker from the definition: D: G -> {0,+1,-1}, |supp D| = k,
sum_g D(g) D(g-x) = lambda for every x != 0, G = C_m1 x ... x C_mr from the key."""
import json, re, sys, csv
import numpy as np
KEY = re.compile(r'^SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)$')
def parse(key):
    v,k,l,ms = KEY.match(key).groups()
    return int(v),int(k),int(l),[int(m) for m in ms.split(',')]
def check(key, P, N):
    v,k,lam,ms = parse(key)
    if int(np.prod(ms)) != v: return 'group order != v'
    for e in P+N:
        if len(e)!=len(ms) or any(not (0<=c<m) for c,m in zip(e,ms)): return 'bad element %r'%(e,)
    sp={tuple(e) for e in P}; sn={tuple(e) for e in N}
    if len(sp)!=len(P) or len(sn)!=len(N): return 'duplicate'
    if sp & sn: return 'P,N overlap'
    if len(sp)+len(sn)!=k: return 'support %d != k'%(len(sp)+len(sn))
    S=np.array([list(e) for e in sp]+[list(e) for e in sn],dtype=np.int64)
    s=np.array([1]*len(sp)+[-1]*len(sn),dtype=np.int64)
    # mixed-radix index of a - b for all pairs
    idx=np.zeros((len(S),len(S)),dtype=np.int64); mult=1
    for i,m in enumerate(ms):
        d=(S[:,None,i]-S[None,:,i])%m
        idx+=d*mult; mult*=m
    auto=np.bincount(idx.ravel(),weights=(s[:,None]*s[None,:]).ravel().astype(np.float64),minlength=v)
    auto=np.rint(auto).astype(np.int64)
    if auto[0]!=k: return 'auto(0)=%d'%auto[0]
    bad=np.nonzero(auto[1:]!=lam)[0]
    if len(bad): return 'auto(x)=%d at %d shifts'%(auto[1+bad[0]],len(bad))
    return 'ok'
if __name__=='__main__':
    sets=json.load(open(sys.argv[1]))['sets']
    out=csv.writer(open(sys.argv[2],'w',newline='',encoding='utf-8'),delimiter='\t'); out.writerow(['key','result'])
    from collections import Counter; c=Counter()
    for key,d in sets.items():
        r=check(key,d['P'],d['N']); c[r]+=1; out.writerow([key,r])
    print(c)
