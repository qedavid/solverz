"""R136 number theory library (own code; imports nothing from scratch/)."""
import math, random

_SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def is_prime(n):
    """Miller-Rabin with the first 13 prime bases: deterministic below 3.3e24; for larger n add 20 random bases."""
    if n < 2: return False
    for p in _SMALL:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    bases = list(_SMALL)
    if n >= 3317044064679887385961981:
        rng = random.Random(n)
        bases += [rng.randrange(2, n - 1) for _ in range(20)]
    for a in bases:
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
    rng = random.Random(n ^ 0x5EED)
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 128
        g, r, q = 1, 1, 1
        while g == 1:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n; q = q * abs(x - y) % n
                g = math.gcd(q, n); k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n; g = math.gcd(abs(x - ys), n)
        if g != n: return g

def factor(n):
    """dict prime -> exponent"""
    out = {}
    def add(p, e=1): out[p] = out.get(p, 0) + e
    for p in range(2, 1000):
        while n % p == 0: add(p); n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1: continue
        if is_prime(m): add(m); continue
        r = math.isqrt(m)
        if r * r == m: stack += [r, r]; continue
        d = _rho(m); stack += [d, m // d]
    return dict(sorted(out.items()))

def mult_order(a, m):
    """order of a mod m (gcd(a, m) = 1), via the factorization of lambda(m)"""
    if m == 1: return 1
    fm = factor(m)
    lam = 1
    for p, e in fm.items():
        l = (p - 1) * p ** (e - 1) if p > 2 else (1 if e == 1 else 2 if e == 2 else 2 ** (e - 2))
        lam = lam * l // math.gcd(lam, l)
    o = lam
    for q in factor(lam):
        while o % q == 0 and pow(a, o // q, m) == 1: o //= q
    return o

def divisors_from(f):
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield []; return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k): yield [k] + rest

def abelian_groups(f):
    """all abelian groups of order prod p^e, as lists of prime-power cyclic factors"""
    gs = [[]]
    for p, e in f.items():
        gs = [g + [p ** k for k in part] for g in gs for part in partitions(e)]
    return gs

def exponent(g):
    e = 1
    for c in g: e = e * c // math.gcd(e, c)
    return e

def jacobi(a, n):
    a %= n; res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: res = -res
        a %= n
    return res if n == 1 else 0
