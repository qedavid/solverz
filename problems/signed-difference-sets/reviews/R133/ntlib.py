"""Own number theory for R133 (no code shared with scratch/lander): Miller-Rabin, Pollard rho (Brent),
factorisation, multiplicative order, abelian group types."""
import math, random, ctypes

def below_normal():
    try:
        ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
    except Exception:
        pass

_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)

def is_prime(n):
    """Deterministic for n < 3.3e24 (first 13 prime bases); strong probable prime to 20 bases beyond."""
    if n < 2: return False
    for p in _BASES:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in _BASES:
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
    rng = random.Random(n)
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 128
        g = r = q = 1
        while g == 1:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n); k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if g != n: return g

def factor(n, out=None):
    """dict prime -> exponent"""
    if out is None: out = {}
    if n == 1: return out
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        while n % p == 0:
            out[p] = out.get(p, 0) + 1; n //= p
    if n == 1: return out
    if is_prime(n):
        out[n] = out.get(n, 0) + 1; return out
    d = _rho(n)
    factor(d, out); factor(n // d, out)
    return out

def order_mod(a, n, fac_phi=None):
    """multiplicative order of a mod n (gcd(a, n) = 1), via the Carmichael function"""
    if n == 1: return 1
    fn = factor(n)
    lam = 1
    for p, e in fn.items():
        l = (p - 1) * p ** (e - 1)
        lam = lam * l // math.gcd(lam, l)
    o = lam
    for p in factor(lam):
        while o % p == 0 and pow(a, o // p, n) == 1: o //= p
    assert pow(a, o, n) == 1
    return o

def partitions(a, maxpart=None):
    if maxpart is None: maxpart = a
    if a == 0: yield []; return
    for first in range(min(a, maxpart), 0, -1):
        for rest in partitions(a - first, first): yield [first] + rest

def group_types(N):
    """all abelian groups of odd order N as lists of cyclic factors (prime powers)"""
    fs = sorted(factor(N).items())
    res = [[]]
    for p, a in fs:
        res = [g + [p ** e for e in part] for g in res for part in partitions(a)]
    return res

def exponent(g):
    e = 1
    for c in g: e = e * c // math.gcd(e, c)
    return e

def kernel_size(g, d):
    """|{h in prod Z_c : d h = 0}|"""
    s = 1
    for c in g: s *= math.gcd(c, d)
    return s
