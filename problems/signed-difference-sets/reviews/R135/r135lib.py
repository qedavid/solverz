# R135 library (independent of FAM2's code): primality with Pratt certificates, Pollard-Brent, ord_p(2),
# imaginary quadratic fields Q(sqrt(-D)) (D = 7 mod 8): principality of P^j by form reduction and by brute force.
import math, random
from fractions import Fraction as Fr

SMALL = [p for p in range(2, 2000) if all(p % q for q in range(2, int(p ** 0.5) + 1))]

def mr(n, bases):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in bases:
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

def probable_prime(n):
    if n < 2: return False
    for p in SMALL[:60]:
        if n % p == 0: return n == p
    return mr(n, SMALL[:40])

def brent(n, rng):
    if n % 2 == 0: return 2
    while True:
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 256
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

def factor(n, rng=None):
    rng = rng or random.Random(135)
    f = {}
    for p in SMALL:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if probable_prime(m):
            f[m] = f.get(m, 0) + 1; continue
        d = brent(m, rng); st += [d, m // d]
    return dict(sorted(f.items()))

_cert = {}
def proven_prime(p):
    """Pratt/Lucas certificate: a witness of order p - 1, recursively (all primes of p - 1 proven)."""
    if p in _cert: return _cert[p]
    if p < 2000:
        _cert[p] = p in SMALL; return _cert[p]
    if not probable_prime(p):
        _cert[p] = False; return False
    fs = factor(p - 1)
    assert all(proven_prime(q) for q in fs), p
    for a in range(2, 1000):
        if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1) // q, p) != 1 for q in fs):
            _cert[p] = True; return True
    raise RuntimeError(p)

_ordc = {}
def ord2p(p):
    if p in _ordc: return _ordc[p]
    o = p - 1
    for q in factor(p - 1):
        while o % q == 0 and pow(2, o // q, p) == 1: o //= q
    _ordc[p] = o; return o

def v2(x):
    return (x & -x).bit_length() - 1

# ---- forms of discriminant -D (D = 3 mod 4), my own reduction ----
def reduce(a, b, c):
    while True:
        if b > a or b <= -a:
            k = (a - b) // (2 * a)
            b, c = b + 2 * a * k, a * k * k + b * k + c
        elif a > c or (a == c and b < 0):
            a, b, c = c, -b, a
        else:
            return a, b, c

def sqrt_mod_2pow(D, m):
    """odd x with x^2 = -D mod 2^m (D = 7 mod 8), built bit by bit."""
    x = 1
    for k in range(3, m):
        if (x * x + D) % (1 << (k + 1)): x += 1 << (k - 1)
    assert (x * x + D) % (1 << m) == 0
    return x

def pj_principal(D, j, x2):
    """Is P^j principal in Q(sqrt(-D))? P^j = (2^j, (b + sqrt(-D))/2), b = x2 mod 2^(j+1) odd."""
    b = x2 % (1 << (j + 1))
    assert (b * b + D) % (1 << (j + 2)) == 0
    return reduce(1 << j, b, (b * b + D) >> (j + 2)) == (1, 1, (D + 1) // 4)

def least_c(D, cmax):
    """least c in [1, cmax] with P^(2c) principal (None if none)."""
    x2 = sqrt_mod_2pow(D, 2 * cmax + 6)
    for c in range(1, cmax + 1):
        if pj_principal(D, 2 * c, x2): return c
    return None

def least_c_brute(D, cmax):
    """least c <= cmax with u^2 + D v^2 = 4^(c+1), v != 0 (any such gives P^(2c') principal, c' <= c; and
    P^(2c) principal gives one): by definition, no forms."""
    for c in range(1, cmax + 1):
        N = 4 ** (c + 1); v = 1
        while D * v * v <= N:
            r_ = N - D * v * v; u = math.isqrt(r_)
            if u * u == r_ and (u - v) % 2 == 0: return c
            v += 1
    return None

def gen_p2c(D, c):
    """all (u, v), v > 0, u^2 + D v^2 = 4^(c+1) (brute force), i.e. elements (u + v sqrt(-D))/2 of norm 4^c."""
    N = 4 ** (c + 1); out = []; v = 1
    while D * v * v <= N:
        r_ = N - D * v * v; u = math.isqrt(r_)
        if u * u == r_ and (u - v) % 2 == 0: out += [(u, v), (-u, v)] if u else [(0, v)]
        v += 1
    return out

def lowprio():
    try:
        import ctypes
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)   # BELOW_NORMAL_PRIORITY_CLASS
    except Exception:
        pass

def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)

def ord2mod(d, fac):
    """order of 2 mod d = prod p^e (fac), from the prime orders."""
    o = 1
    for p, e in fac.items():
        op = ord2p(p); pe = p ** e
        while pow(2, op, pe) != 1: op *= p
        o = o * op // math.gcd(o, op)
    return o

def minus1_in_2(d, fac):
    """-1 in <2> mod d, by direct computation."""
    o = ord2mod(d, fac)
    return o % 2 == 0 and pow(2, o // 2, d) == d - 1
