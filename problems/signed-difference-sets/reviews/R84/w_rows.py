"""Angle 1 recomputed: parameters, Tan group (literal hq), q, B, M, L and the weight equation W, exact."""
import math, itertools
from common_ref import rows, primes, tan_units, selfconj

def alphabet(p, B):
    return [(0,) + v for v in itertools.product(range(-B, B + 1), repeat=p - 1) if max((0,) + v) - min((0,) + v) <= B]

def wt(p, y):
    return p * sum(x * x for x in y) - sum(y) ** 2

R = rows() if __name__ == "__main__" else {}
ids = [] if __name__ != "__main__" else "N4581 N7514 N49791 N50113 N49845 N50053 N49808 N50136 N49809 N50137 N49942 N50012 N10370 N20770 N29226 N16674 N59855 N59856".split()
for i in ids:
    x = R[i]; v, k, lam = x["v"], x["k"], x["lam"]; n = k - lam
    s2 = k + lam * (v - 1); s = math.isqrt(s2)
    for p in primes(math.gcd(v, n)):
        if p == 2: continue
        for r in primes(v):
            if r == p or n % r == 0: continue
            Ts = tan_units(p, r, n); ts = sorted({T % r for T in Ts}); L = len(ts)
            if L == 1: continue
            c = v // (p * r)
            q = p if (selfconj(p, r) and n % (p * p) == 0) else 1
            B = 2 * c // q; M = n // (q * q)
            Ws = sorted({wt(p, y) for y in alphabet(p, B)})
            # solvability of (p-1)M = w0 + L*(w1+...+wm), m = (r-1)/L
            m = (r - 1) // L; tot = (p - 1) * M
            reach = {0}
            for _ in range(m):
                reach = {a + w for a in reach for w in Ws if a + w <= tot // L}
            sol = [(w0, S) for w0 in Ws for S in reach if w0 + L * S == tot]
            print(i, x["ds"], (v, k, lam), "n", n, "s^2", s2, "sq" if s * s == s2 else "NOTSQ",
                  (p, r, c, q, M, L), "W-solutions", len(sol), sol[:3])
