"""E4: list DS parameter sets (v,k,lambda), 2 <= k <= v/2, k(k-1) = lambda(v-1), with a prime p, p || n, p || v, v < p^2.

Also flags BRC (v odd: x^2 = n y^2 + (-1)^((v-1)/2) lambda z^2 needs a nontrivial solution; checked via Hilbert symbols)
and v even (Schutzenberger: n square, so p || n impossible)."""
import sys
from math import isqrt

VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000

def factor(m):
    f = {}; d = 2
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1; m //= d
        d += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f

def hilbert(a, b, p):
    """Hilbert symbol (a,b)_p for nonzero integers, p odd prime or 2."""
    def split(x):
        e = 0
        while x % p == 0:
            x //= p; e += 1
        return e, x
    al, u = split(a); be, w = split(b)
    if p != 2:
        leg = lambda x: 1 if pow(x % p, (p - 1) // 2, p) == 1 else -1
        s = (-1) ** (al * be * ((p - 1) // 2))
        return s * leg(u) ** be * leg(w) ** al
    eps = lambda x: ((x - 1) // 2) % 2
    om = lambda x: ((x * x - 1) // 8) % 2
    e = eps(u) * eps(w) + al * om(w) + be * om(u)
    return (-1) ** (e % 2)

def brc_ok(v, k, lam):
    n = k - lam
    if v % 2 == 0:
        return isqrt(n) ** 2 == n
    b = (-1) ** ((v - 1) // 2) * lam
    # x^2 = n y^2 + b z^2 solvable iff (n, b)_q = 1 for all q (and real: n > 0 so fine)
    primes = set(factor(n)) | set(factor(abs(b))) | {2}
    return all(hilbert(n, b, q) == 1 for q in primes)

hits = []
for v in range(4, VMAX + 1):
    fv = factor(v)
    for k in range(2, v // 2 + 1):
        if (k * (k - 1)) % (v - 1):
            continue
        lam = k * (k - 1) // (v - 1); n = k - lam
        fn = factor(n)
        ps = [p for p in fv if fv[p] == 1 and fn.get(p, 0) == 1 and v < p * p]
        if ps:
            hits.append((v, k, lam, n, ps, brc_ok(v, k, lam)))
print(f"v <= {VMAX}: {len(hits)} parameter sets in E4's range; BRC-admissible: {sum(h[5] for h in hits)}")
for h in hits[:40]:
    print(h)
