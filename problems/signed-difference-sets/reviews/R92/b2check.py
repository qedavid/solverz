# On the complete normalised lists of flat F on Z_3^2 and Z_3^3 (flat3.py), check B1-B4 exactly with integers:
# F^3 computed by direct convolution; eps, T from the Fourier values; mu_g from S_g; B2 identity; |mu_g| set.
import sys, itertools; sys.path.insert(0, '.'); sys.path.insert(0, '../../..')
from flat3 import enumerate_flat, values, mul_omega_inv, norm
def mulz(x, y):  # (a + b w)(c + d w), w^2 = -1 - w
    a, b = x; c, d = y; return (a * c - b * d, a * d + b * c - b * d)
def cube(x): return mulz(x, mulz(x, x))
def conj(x): a, b = x; return (a - b, -b)
def v3(x):
    x = abs(x); c = 0
    while x and x % 3 == 0: x //= 3; c += 1
    return c
for r, ns in ((2, (7, 13, 19, 28, 61)), (3, (7, 13, 19, 28, 31, 37, 52, 61, 73))):
    pts = list(itertools.product(range(3), repeat=r))
    for n in ns:
        p = n if n in (7, 13, 19, 31, 37, 61, 73) else {28: 7, 52: 13}[n]; m = {28: 2, 52: 2}.get(n, 1)
        a, b = next((a, b) for a in range(1, 30) for b in range(1, a + 1) if a * a - a * b + b * b == p)
        pi = (a, b); A = 2 * a - b; P = A ** 3 - 3 * p * A; Q = 3 * a * b * (a - b); w = v3(a * b * (a - b))
        pi3 = cube(pi); pib3 = cube(conj(pi))
        tot = 0; musets = {}; bad = 0
        for s in range(3 ** r):
            order, sols = enumerate_flat(r, n, s)
            for sol in sols:
                tot += 1
                F = values(order, sol, s, r)
                # chi_y(F) for canonical y is the stored value x (convention F(g) = (1/3^r) sum X w^{-y.g}); conj for -y
                eps = set(); T = []
                for y, x in zip(order, sol):
                    c3 = cube(x)
                    for e in (1, -1):
                        if c3 == (e * m ** 3 * pi3[0], e * m ** 3 * pi3[1]): eps.add(e); T.append(y)
                        elif c3 == (e * m ** 3 * pib3[0], e * m ** 3 * pib3[1]): eps.add(e); T.append(tuple((-u) % 3 for u in y))
                if len(eps) != 1 or len(T) != len(order): bad += 1; continue
                e = eps.pop()
                for g in pts:
                    c = sum(F[x] * F[y_] * F[tuple((gg - xx - yy) % 3 for gg, xx, yy in zip(g, x, y_))] for x in pts for y_ in pts)
                    if not any(g):
                        if (c - s) % 3: bad += 1
                        continue
                    # S_g = sum_{chi in T} chi(g)^{-1}: with X stored as sum F w^{y.g}?  use exponent -y.g
                    S = (0, 0)
                    for y in T:
                        j = sum(u * v for u, v in zip(y, g)) % 3
                        z = (1, 0)
                        for _ in range(j): z = mul_omega_inv(z)
                        S = (S[0] + z[0], S[1] + z[1])
                    # S = c0 + c1 w = (2c0 - c1)/2 + c1 sqrt(-3)/2 ; mu = c1
                    if 2 * S[0] - S[1] != -1: bad += 1
                    mu = S[1]
                    if 2 * 3 ** r * c != 2 * s ** 3 - e * m ** 3 * (P + 3 * Q * mu) and 2 * 3 ** r * c != 2 * s ** 3 - e * m ** 3 * (P - 3 * Q * mu): bad += 1
                    if c % 3: bad += 1
                    musets.setdefault(abs(mu), 0); musets[abs(mu)] += 1
        print(f"Z_3^{r} n={n} (p={p}, m={m}, w={w}): normalised F {tot}, violations {bad}, |mu_g| histogram {dict(sorted(musets.items()))}", flush=True)
