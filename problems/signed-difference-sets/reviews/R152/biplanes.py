# R152: Gordon 2022 Sec. 4 says the lambda = 2 members with n = 4^t <= 2^30 have G cyclic. v = 1 + k(k-1)/2, k = 4^t + 2.
# Check: is v squarefree (then every abelian group of order v is cyclic)?
import random, math
def isprime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); f=lambda x:(x*x+c)%n; x=y=random.randrange(2,n); d=1
        while d==1: x=f(x); y=f(f(y)); d=math.gcd(abs(x-y),n)
        if d!=n: return d
def factor(n,out):
    if n==1: return
    if isprime(n): out.append(n); return
    d=rho(n); factor(d,out); factor(n//d,out)
for t in range(1,16):
    k=4**t+2; v=1+k*(k-1)//2; f=[]; factor(v,f)
    print(t, v, 'squarefree' if len(f)==len(set(f)) else 'NOT squarefree', sorted(f)[:6])
