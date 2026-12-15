"""R146: Proposition "non-cyclic complements" (dagger) as printed: (1) the five open cases it would exclude,
(2) parts (a) and (b) on every stored set that meets the printed hypotheses."""
from itertools import product
from math import gcd, lcm
import numpy as np
from common import *


def two_squares(m):
    return any(isqrt_exact(m - a * a) is not None for a in range(int(m ** 0.5) + 1))


def hyp_delta(Hq, p, n):
    """For every delta != 0 in H = prod C_q with (p-1) delta = 0: a character theta of H with theta(delta) = -1
    of order 2, or of order 4 while n/p is not a sum of two squares."""
    homs = [a for a in product(*[[x for x in range(4) if (q * x) % 4 == 0] for q in Hq])]
    np_ok4 = not (n % p == 0 and two_squares(n // p))
    for d in product(*[range(q) for q in Hq]):
        if not any(d) or any(((p - 1) * x) % q for x, q in zip(d, Hq)):
            continue
        good = False
        for a in homs:
            if sum(ai * di for ai, di in zip(a, d)) % 4 != 2:
                continue
            if all(ai % 2 == 0 for ai in a) or np_ok4:
                good = True
                break
        if not good:
            return False
    return True


def ts_for(qs, ip, n):
    ex = lcm(*qs)
    q = qs[ip]
    expH = lcm(*[x for i, x in enumerate(qs) if i != ip] or [1])
    return [t for t in range(1, ex) if gcd(t, ex) == 1 and t % expH == 1 % expH and
            all(in_decomp(t, r, ex) for r in factor(abs(n)))]


def prim(t, p):
    x, c = t % p, 1
    while x != 1:
        x, c = x * t % p, c + 1
    return c == p - 1


print("== the five open cases")
for name, v, k, lam, qs, ip in [("N25493", 308, 187, 66, (2, 2, 7, 11), 3), ("N25503", 308, 209, 88, (2, 2, 7, 11), 3),
                                ("N54221", 440, 245, 20, (2, 2, 2, 5, 11), 3), ("N43541", 396, 231, 6, (2, 2, 9, 11), 2),
                                ("N54604", 441, 224, 28, (3, 3, 49), 2)]:
    n = k - lam
    q = qs[ip]
    p = min(factor(q))
    Hq = [x for i, x in enumerate(qs) if i != ip]
    nH = v // q
    assert gcd(n, nH) == 1 and nH % p
    ts = ts_for(qs, ip, n)
    if q == p:
        ts = [t for t in ts if prim(t, p)]
        hyp = bool(ts) and not (n % p == 0 and isqrt_exact(n // p) is not None) and hyp_delta(Hq, p, n)
        concl = isqrt_exact(n) is not None and n <= 4 * nH and (p < 5 or (p - 4) * (n - nH) <= 3 * lam)
        print(name, (v, k, lam), "p =", p, "(a): t exists", bool(ts), "hypotheses", hyp, "| n square", isqrt_exact(n) is not None,
              "n <= 4|H|:", n, "<=", 4 * nH, "; (p-4)(n-|H|) <= 3 lambda:", (p - 4) * (n - nH), "<=", 3 * lam, "| conclusion holds:", concl)
    else:
        ts = [t for t in ts if t % q == (1 + q // p) % q]
        print(name, (v, k, lam), "p =", p, "(b): t exists", bool(ts), "| p(p-1)n <= (v/p)(p^2-1):", p * (p - 1) * n, "<=",
              (v // p) * (p * p - 1), "| conclusion holds:", p * (p - 1) * n <= (v // p) * (p * p - 1))

print("== stored sets")
ta = tabad = tb = tbbad = 0
for o in all_objects():
    dims, v, k, lam, D = load(o)
    E = split(D)
    qs = E.shape
    ps = [min(factor(q)) if q > 1 else 1 for q in qs]
    n = k - lam
    if n == 0:
        continue
    for ip, (q, p) in enumerate(zip(qs, ps)):
        if p in (1, 2) or ps.count(p) != 1:
            continue
        nH = v // q
        if gcd(n, nH) != 1:
            continue
        Hq = [x for i, x in enumerate(qs) if i != ip]
        ts = ts_for(qs, ip, n)
        if q == p:
            ts = [t for t in ts if prim(t, p)]
            if not ts or (n % p == 0 and isqrt_exact(n // p) is not None) or not hyp_delta(Hq, p, n):
                continue
            ta += 1
            A = np.moveaxis(E, ip, 0).reshape(p, -1)
            ok = False
            for sh in product(*[range(x) for x in qs]):
                B = np.moveaxis(np.roll(E, sh, axis=tuple(range(len(qs)))), ip, 0).reshape(p, -1)
                if all(len(set(B[1:, y])) == 1 for y in range(B.shape[1])):
                    Aa, X0 = B[1], B[0] - B[1]
                    if int((Aa * (p * Aa + 2 * X0)).sum()) == lam and int(X0.sum()) ** 2 == n == int((X0 * X0).sum()):
                        ok = True
                        break
            ok &= isqrt_exact(n) is not None and n <= 4 * nH and (p < 5 or (p - 4) * (n - nH) <= 3 * lam)
            tabad += not ok
            if not ok:
                print("  (a) fails on", o, dims, (v, k, lam), "p =", p)
        else:
            ts = [t for t in ts if t % q == (1 + q // p) % q]
            if not ts:
                continue
            tb += 1
            okb = p * (p - 1) * n <= (v // p) * (p * p - 1)
            tbbad += not okb
print("(a): (set, p) pairs in the printed hypotheses:", ta, "violations:", tabad, "| (b): pairs", tb, "violations", tbbad)

print("== the hypothesis on delta in group terms: a character of order 2 with theta(delta) = -1 exists iff delta is not in 2H;")
print("   one of order dividing 4 exists iff delta is not in 4H")
bad = 0
tested = 0
for Hq in [(2,), (4,), (8,), (2, 2), (2, 4), (4, 4), (2, 8), (4, 8), (2, 2, 4), (3, 4), (2, 6), (16,), (2, 16), (5, 8)]:
    homs = [a for a in product(*[[x for x in range(4) if (q * x) % 4 == 0] for q in Hq])]
    H = list(product(*[range(q) for q in Hq]))
    twoH = {tuple((2 * x) % q for x, q in zip(h, Hq)) for h in H}
    fourH = {tuple((4 * x) % q for x, q in zip(h, Hq)) for h in H}
    for d in H:
        if not any(d):
            continue
        o2 = any(sum(a * x for a, x in zip(hm, d)) % 4 == 2 and all(a % 2 == 0 for a in hm) for hm in homs)
        o4 = any(sum(a * x for a, x in zip(hm, d)) % 4 == 2 for hm in homs)
        tested += 1
        bad += (o2 != (d not in twoH)) or (o4 != (d not in fourH))
print("pairs (H, delta) tested:", tested, "disagreements:", bad)
