# Small number-theory helpers (no external packages).
import math, random

def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def _rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1, n); x = y = random.randrange(0, n); d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n: return d

def factor(n):
    """dict prime -> exponent"""
    f = {}
    def rec(m):
        if m == 1: return
        if is_prime(m):
            f[m] = f.get(m, 0) + 1; return
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
            if m % p == 0:
                f[p] = f.get(p, 0) + 1; rec(m // p); return
        d = _rho(m); rec(d); rec(m // d)
    rec(n)
    return dict(sorted(f.items()))

def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p**i for d in ds for i in range(e + 1)]
    return sorted(ds)

def order(a, m):
    """multiplicative order of a mod m (gcd(a,m)=1)"""
    assert math.gcd(a, m) == 1
    # phi(m)
    phi = 1
    for p, e in factor(m).items(): phi *= (p - 1) * p**(e - 1)
    o = phi
    for p in factor(phi):
        while o % p == 0 and pow(a, o // p, m) == 1: o //= p
    return o

def v2(x):
    c = 0
    while x % 2 == 0: x //= 2; c += 1
    return c

def cls(p):
    """class of an odd prime p: v2(ord_p(2)); 0 = odd order (2 never self-conjugate)"""
    return v2(order(2, p))

def abelian_groups(n):
    """all abelian groups of order n as lists of prime-power invariants"""
    def parts(e, mx=None):
        if mx is None: mx = e
        if e == 0: yield []; return
        for i in range(min(e, mx), 0, -1):
            for r in parts(e - i, i): yield [i] + r
    res = [[]]
    for p, e in factor(n).items():
        res = [g + [p**i for i in pt] for g in res for pt in parts(e)]
    return res
