"""B2/B3 on all f in {0,+-1}^(Z_p x V) meeting only the faithful-character condition: per n with I = (Z/p)^x,
find (u0, eps, h) with c_(g u) = eps * shift_h(c_u), c_u = D_(u+u0) - D_(u0); report eps and ord h against B3.
Usage: python b3test.py p V1 [V2..]"""
import sys, math, itertools, collections
import numpy as np
from mitm import run
from rowcheck import fac, order, gen_sub
from twist import selfconj
p = int(sys.argv[1]); Vf = [int(t) for t in sys.argv[2:]]
Vo = math.prod(Vf); v = p * Vo
w = 1
for f in Vf: w = w * f // math.gcd(w, f)
m1 = 1
for r, e in fac(w).items():
    if (p - 1) % r == 0: m1 *= r ** e
sc = selfconj(p, m1)
nmax = int(v * v / (v - v // p))
ns = []
for n in range(1, nmax + 1):
    if math.gcd(n, Vo) != 1: continue
    n1 = n
    while n1 % p == 0: n1 //= p
    I = {t for t in range(1, p)}
    for q in fac(n1): I &= gen_sub([pow(q, order(q, w), p)], p)
    if len(I) == p - 1: ns.append(n)
out = run(p, 1, Vf, ns)
g = next(x for x in range(2, p + 1) if len({pow(x, j, p) for j in range(p - 1)}) == p - 1)
for n in ns:
    sols, X, imgs, els = out[n]
    if not sols: continue
    stats = collections.Counter(); nostruct = 0
    for s in sols:
        S = np.zeros((p,) + tuple(Vf), dtype=int)
        for vi, el in enumerate(els):
            pre = imgs[X[s[vi]]]
            for u in range(p): S[(u,) + el] = pre[u]
        found = set()
        for u0 in range(p):
            c = {u: S[(u + u0) % p] - S[u0] for u in range(1, p)}
            for h in els:
                for eps in (1, -1):
                    if all(np.array_equal(c[(g * u) % p], eps * np.roll(c[u], shift=tuple(-x for x in h), axis=tuple(range(len(Vf))))) for u in range(1, p)):
                        oh = 1
                        while any((oh * x) % f for x, f in zip(h, Vf)): oh += 1
                        found.add((eps, oh))
        if not found: nostruct += 1
        for fd in found: stats[fd] += 1
    sq = math.isqrt(n) ** 2 == n
    print('Z_%d x %s n=%d (square %s) m1=%d selfconj %s: %d X, no B2 structure %d, (eps, ord h): %s' % (p, Vf, n, sq, m1, sc, len(sols), nostruct, dict(stats)), flush=True)
