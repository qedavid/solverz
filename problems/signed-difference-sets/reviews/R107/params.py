# Tiny check: parameter sets of LMS 2009 Thm 1.3 (i) and (ii) for n = 4^t.
# (i): lambda = 2m, m odd, m | n-1 (derived: lambda | n(n-1), n a power of 2); (ii): lambda = n/2.
from math import gcd
def divisors(x):
    d=[]; i=1
    while i*i<=x:
        if x%i==0:
            d.append(i)
            if i*i!=x: d.append(x//i)
        i+=1
    return sorted(d)
def v_of(n,lam):
    num=n*n-n
    if num%lam: return None
    return num//lam+2*n+lam
for t in range(2,9):
    n=4**t
    rows_i=[]
    for lam in range(2,n,4):          # lambda = 2 mod 4, lambda < n
        v=v_of(n,lam)
        if v is None: continue
        k=n+lam
        assert (v-1)*lam==k*(k-1) and v%4==2 and 2*k<v, (n,lam,v)
        rows_i.append((v,k,lam))
    lam2=n//2; v2=v_of(n,lam2); k2=n+lam2
    assert v2==9*2**(2*t-1)-2 and k2==3*2**(2*t-1)
    # cross-check divisor characterisation
    ms=[m for m in divisors(n-1) if m%2==1 and 2*m<n]
    assert sorted(2*m for m in ms)==sorted(l for (_,_,l) in rows_i)
    print(f"t={t} n={n}: case (i) parameter sets: {len(rows_i)}; first {rows_i[:3]}; case (ii): {(v2,k2,lam2)}")
