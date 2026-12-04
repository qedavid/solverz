"""R134: small number-theory library written for this review (no code shared with the ADIC scripts).
Miller-Rabin, Pollard rho, multiplicative order, binary quadratic forms of discriminant D < 0
(reduction, composition), class number by counting reduced forms and by Dirichlet's formula."""
import math, random

def is_prime(n):
    if n < 2: return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    for q in small:
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1, n); y = random.randrange(n); g = 1; q = 1; r = 1
        while g == 1:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n; q = q * abs(x - y) % n
                g = math.gcd(q, n); k += 128
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n; g = math.gcd(abs(x - ys), n)
        if g != n: return g

def factor(n):
    """dict prime -> exponent"""
    out = {}
    def rec(n):
        if n == 1: return
        if is_prime(n): out[n] = out.get(n, 0) + 1; return
        for q in range(2, 1000):
            if n % q == 0:
                out[q] = out.get(q, 0) + 1; rec(n // q); return
        d = rho(n); rec(d); rec(n // d)
    rec(n)
    return out

def order(a, n):
    """multiplicative order of a mod n (gcd(a, n) = 1), via the factorisation of Carmichael's lambda"""
    f = factor(n); lam = 1
    for q, e in f.items():
        l = (q - 1) * q ** (e - 1) if q != 2 else (1 if e == 1 else 2 if e == 2 else 2 ** (e - 2))
        lam = lam * l // math.gcd(lam, l)
    o = lam
    for q in factor(lam):
        while o % q == 0 and pow(a, o // q, n) == 1: o //= q
    assert pow(a, o, n) == 1
    return o

def egcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b; a, b = b, a - q * b; x0, x1 = x1, x0 - q * x1; y0, y1 = y1, y0 - q * y1
    return a, x0, y0

def reduce_form(f):
    a, b, c = f
    while True:
        if c < a: a, b, c = c, -b, a; continue
        if b > a or b <= -a:
            k = (a - b) // (2 * a)          # b + 2ak in (-a, a]
            c = c + b * k + a * k * k; b = b + 2 * a * k; continue
        if a == c and b < 0: b = -b
        return (a, b, c)

def compose(f1, f2, D):
    a1, b1, c1 = f1; a2, b2, c2 = f2
    s = (b1 + b2) // 2
    g1, x1, y1 = egcd(a1, a2)
    e, x2, z = egcd(g1, s)
    x, y = x2 * x1, x2 * y1                # x a1 + y a2 + z s = e
    a3 = a1 * a2 // (e * e)
    num = x * a1 * b2 + y * a2 * b1 + z * ((b1 * b2 + D) // 2)
    assert num % e == 0
    b3 = num // e
    assert (b3 * b3 - D) % (4 * a3) == 0
    return reduce_form((a3, b3, (b3 * b3 - D) // (4 * a3)))

def class_number_forms(D):
    """number of reduced primitive forms of discriminant D < 0, D = 1 mod 4"""
    h = 0; a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b - D) % 2: continue
            if (b * b - D) % (4 * a): continue
            c = (b * b - D) // (4 * a)
            if c < a: continue
            if a == c and b < 0: continue
            if math.gcd(math.gcd(a, b), c) != 1: continue
            h += 1
        a += 1
    return h

def class_number_dirichlet(p):
    """h(Q(sqrt(-p))), p prime = 3 mod 4, p > 3: h = sum_{a<p/2} (a/p) / (2 - (2/p))"""
    import numpy as np
    qr = np.zeros(p, dtype=bool)
    a = np.arange(1, (p - 1) // 2 + 1, dtype=np.int64)
    qr[(a * a) % p] = True
    half = qr[1:(p - 1) // 2 + 1]
    s = int(2 * half.sum() - half.size)
    chi2 = 1 if p % 8 in (1, 7) else -1
    assert s % (2 - chi2) == 0
    return s // (2 - chi2)

def class_order_prime_over_2(p):
    """order of the class of a prime above 2 in Cl(Q(sqrt(-p))), p = 7 mod 8"""
    D = -p; assert p % 8 == 7
    f = reduce_form((2, 1, (1 + p) // 8)); one = reduce_form((1, 1, (1 + p) // 4))
    cur, j = f, 1
    while cur != one:
        cur = compose(cur, f, D); j += 1
    return j

def least_primitive_norm_exp(p, jmax):
    """least j <= jmax with u^2 + p v^2 = 2^(j+2), u, v odd (a primitive element of norm 2^j in O_{Q(sqrt(-p))})"""
    for j in range(1, jmax + 1):
        N = 1 << (j + 2); v = 1
        while p * v * v < N:
            r = N - p * v * v; u = math.isqrt(r)
            if u * u == r and u % 2 == 1: return j
            v += 2
    return None
