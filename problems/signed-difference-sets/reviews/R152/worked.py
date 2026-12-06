# R152: Section 10.5's worked case (45,33,2) in Z3xZ15: integer vectors on the quotients Z3, Z5, Z3xZ3 with the properties of
# Result 2.5 (a a^(-1) = n + lam c H, sum = s, |a(h)| <= c, sum|a| <= k with k - sum|a| even). Counted for s = 11 and for s = -11.
import itertools
v,k,lam=45,33,2; n=k-lam
def count(shape,s):
    H=list(itertools.product(*[range(m) for m in shape])); N=len(H); c=v//N
    sub=lambda x,y:tuple((a-b)%m for a,b,m in zip(x,y,shape))
    idx={h:i for i,h in enumerate(H)}
    sols=0
    # enumerate by recursion with sum-of-squares pruning
    target=n+lam*c
    def rec(i,vec,ss,sm):
        nonlocal sols
        if ss>target: return
        if i==N:
            if sm!=s or ss!=target: return
            A=sum(abs(x) for x in vec)
            if A>k or (k-A)%2: return
            for g in H[1:]:
                if sum(vec[idx[h]]*vec[idx[sub(h,g)]] for h in H)!=lam*c: return
            sols+=1; return
        for x in range(-c,c+1):
            rec(i+1,vec+[x],ss+x*x,sm+x)
    rec(0,[],0,0); return sols
for shape in [(3,),(5,),(3,3)]:
    print(shape,'s=11:',count(shape,11),'s=-11:',count(shape,-11))
