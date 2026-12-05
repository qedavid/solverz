"""LMS 2009 Thm 1.3, p = 2: list (i) v = lambda = 2 mod 4 and (ii) parameter sets for t = 3..T,
and test K3's hypotheses (w = v/2 = p^a q^b, 2 self-conjugate mod p and mod q, every mixed order either
self-conjugate or index 2). Also flags plain self-conjugacy of 2 mod w (classical Turyn kill)."""
import sys

from math import gcd
def factorint(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f
def _ord_pp(a, p, e):
    m = p**e
    o = (p - 1) * p**(e - 1)
    for r in list(factorint(p - 1)) + ([p] if e > 1 else []):
        while o % r == 0 and pow(a, o // r, m) == 1:
            o //= r
    return o
def n_order(a, m):
    o = 1
    for p, e in factorint(m).items():
        x = _ord_pp(a, p, e)
        o = o * x // gcd(o, x)
    return o


def k3_status(w):
    f = factorint(w)
    if len(f) != 2:
        return None, f
    (p, a), (q, b) = sorted(f.items())
    op, oq = n_order(2, p), n_order(2, q)
    if op % 2 or oq % 2:
        return False, f
    # Wieferich primes would change orders of higher powers; check them exactly on small exponents
    ok = True
    sc_all = True
    for i in range(1, a + 1):
        for j in range(1, b + 1):
            d = p**i * q**j
            o = n_order(2, d)
            phi = (p - 1) * p**(i - 1) * (q - 1) * q**(j - 1)
            sc = pow(2, o // 2, d) == d - 1 if o % 2 == 0 else False
            if not sc:
                sc_all = False
                if phi // o != 2:
                    ok = False
    return (ok, sc_all), f

def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2; c += 1
    return c

T = int(sys.argv[1]) if len(sys.argv) > 1 else 7
for t in range(3, T + 1):
    n = 4**t
    rows = []
    for lam in range(1, n):
        if (n * (n - 1)) % lam:
            continue
        k = n + lam
        if (k * (k - 1)) % lam:
            continue
        v = 1 + k * (k - 1) // lam
        if v % 4 != 2 or not (2 * k < v):
            continue
        fam = None
        if lam % 4 == 2:
            fam = 'i'
        if (v, k, lam) == (9 * 2**(2*t-1) - 2, 3 * 2**(2*t-1), 2**(2*t-1)):
            fam = 'ii'
        if fam is None:
            continue
        w = v // 2
        st, f = k3_status(w)
        o2 = n_order(2, w)
        sc_w = (o2 % 2 == 0 and pow(2, o2 // 2, w) == w - 1)
        print(t, fam, (v, k, lam, n), 'w=', dict(f), 'sc2_mod_w=', sc_w,
              'K3=', 'n/a(#primes!=2)' if st is None else ('no' if st is False else ('yes' if st[0] else 'no(index)')),
              '' if st in (None, False) else ('[all mixed sc]' if st[1] else '[index-2 mixed]'))
