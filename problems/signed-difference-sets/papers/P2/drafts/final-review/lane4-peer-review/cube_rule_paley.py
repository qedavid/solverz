"""Lane 4: test the cube rule (Theorem 4.24) against Paley difference sets in GF(3^r), r odd.
Paley (q, (q-1)/2, (q-3)/4) with q = 3^r has n = (q+1)/4. If n = p*m^2 with p = 1 mod 3 prime and
all primes of m = 2 mod 3, the theorem says r <= 2w+1, w = v3(xy(x-y)), p = x^2-xy+y^2."""
def factorint(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

def rep(p):
    # p = a^2 + 3 b^2 form: x^2-xy+y^2 with x=a+b, y=2b
    import math
    for b in range(0, int(math.isqrt(p//3))+2):
        a2 = p - 3*b*b
        if a2 < 0: break
        a = math.isqrt(a2)
        if a*a == a2: return a+b, 2*b
    return None

def v3(z):
    z = abs(z); c = 0
    if z == 0: return 99
    while z % 3 == 0: z //= 3; c += 1
    return c

for r in range(1, 26, 2):
    q = 3**r; n = (q+1)//4
    f = factorint(n)
    odd = [pp for pp, e in f.items() if e % 2]
    sq = {pp: e for pp, e in f.items() if e % 2 == 0}
    if len(odd) != 1: print(r, n, f, 'not of form p*m^2 with one prime'); continue
    p = odd[0]
    if p % 3 != 1 or f[p] != 1 or any(pp % 3 != 2 for pp in f if pp != p):
        print(r, n, f, 'hypothesis fails'); continue
    x, y = rep(p); w = v3(x*y*(x-y))
    print(r, n, f, 'x,y=', (x, y), 'w=', w, 'bound 2w+1=', 2*w+1, 'OK' if r <= 2*w+1 else 'VIOLATION')
