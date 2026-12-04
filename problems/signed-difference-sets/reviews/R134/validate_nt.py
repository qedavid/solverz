"""R134: validation of r134nt.py on small primes p = 7 mod 8 (r134nt.py: forms vs brute force vs Dirichlet; definition of rigidity)."""
import math
from r134nt import *

ok = 0
for p in range(7, 3000, 8):
    if not is_prime(p): continue
    h1, h2 = class_number_forms(-p), class_number_dirichlet(p)
    o = class_order_prime_over_2(p)
    assert h1 == h2 and h1 % o == 0 and h1 % 2 == 1, (p, h1, h2, o)
    jb = least_primitive_norm_exp(p, 40)
    assert jb == (o if o <= 40 else None), (p, o, jb)
    ok += 1
print('primes p = 7 mod 8 below 3000 checked:', ok)
for p, h in [(7, 1), (23, 3), (31, 3), (47, 5), (71, 7), (79, 5), (103, 5), (127, 5), (151, 7), (167, 11), (191, 13),
             (199, 9), (223, 7), (239, 15), (2143, 13)]:
    assert class_number_forms(-p) == h, p
print('known class numbers h(-p) reproduced (7,23,...,239,2143)')

def rigid_by_definition(p, t):
    """True iff the only x = (u + v sqrt(-p))/2 in O_K with norm 4^t are +-2^t (enumerate all v)"""
    N = 4 * 4 ** t; v = 1
    while p * v * v <= N:
        r = N - p * v * v; u = math.isqrt(r)
        if u * u == r and (u - v) % 2 == 0: return False
        v += 1
    return True

rows = []
for p in [7, 23, 31, 47, 71, 79, 103, 127, 151, 167, 191, 199, 223, 239]:
    o = class_order_prime_over_2(p)
    for t in range(1, 16):
        r = rigid_by_definition(p, t)
        assert r == (o > t), (p, t, o, r)      # the correct criterion (class number odd, so h' = ord)
        if r and o <= 2 * t: rows.append((p, t, o))
print('rigid by definition <=> ord[p] > t: confirmed for 14 primes, t = 1..15')
print('cases rigid although ord[p] <= 2t (the "exactly when ord > 2t" reading is false):', len(rows), 'e.g.', rows[:6])
