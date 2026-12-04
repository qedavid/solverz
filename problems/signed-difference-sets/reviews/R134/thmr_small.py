"""R134: the t <= 12 Theorem R kills listed in adic.md 2.9 (already dead by the solver), recomputed.
usage: python thmr_small.py"""
import math
from r134nt import order, class_order_prime_over_2
sets = [((7050, 266, 10), 47), ((86639390, 262942, 798), 2311), ((1092266, 436906, 174762), 1279),
        ((88617382, 1061286, 12710), 2591), ((10101282, 1188386, 139810), 967), ((5138022, 1468006, 419430), 3583),
        ((17476266, 6990506, 2796202), 5119), ((240610444434, 16778386, 1170), 2311)]
for (v, k, lam), p in sets:
    w, n, m = v // 2, k - lam, lam // 2; t = (n.bit_length() - 1) // 2
    assert n == 4 ** t and k * (k - 1) == lam * (v - 1)
    R = 2 ** t; mp, mm = math.gcd(m, R + 1), math.gcd(m, R - 1); assert mp * mm == m
    w0, w1 = (k + R) // 2 // mp, (k - R) // 2 // mm; assert w0 * w1 == w
    side = 0 if w0 % p == 0 else 1; assert (w0 if side == 0 else w1) % p == 0
    big = p * R > mp * w0 if side == 0 else mm * w1 + R * p > w
    o = order(2, p); g = (p - 1) // o; sc = o % 2 == 0 and pow(2, o // 2, p) == p - 1
    co = class_order_prime_over_2(p) if g == 2 and not sc else None
    print(f't={t} {(v, k, lam)} p={p} in w{side} big={big} index={g} sc={sc} ord[P]={co} rigid={co is not None and co > t}')
