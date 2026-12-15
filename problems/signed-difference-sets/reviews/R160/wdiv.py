"""Lane 1 U1 text after Theorem 6.7: n = p, v = p*w, s^2 = p(1+lambda w), |s| <= k <= v; does w | p-1 follow?"""

def isprime(n): return n > 1 and all(n % d for d in range(2, int(n**.5) + 1))
def primefactors(n):
    out, d = [], 2
    while d*d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
bad = []
for p in range(3, 120):
    if not isprime(p): continue
    for w in range(3, 8*p):
        if not any(r % 2 and r != p for r in primefactors(w)): continue   # needs an odd prime r != p dividing w
        for sp in range(1, w + 1):
            num = p*sp*sp - 1
            if num % w: continue
            lam = num // w; k = p + lam
            if p*sp <= k <= p*w and (k - p*sp) % 2 == 0:
                if (p - 1) % w: bad.append((p, w, sp, lam, k))
print(len(bad), bad[:15])
