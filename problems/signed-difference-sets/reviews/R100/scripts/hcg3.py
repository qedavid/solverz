"""HCG Thm 4.1 shape with m = 3 (odd, outside HCG's range): G = Z3 x GF(27) x GF(27), D' = quadratic character of GF(27)."""
import itertools, cmath
# GF(27) = F3[a]/(a^3 - a - 1) (a^3 = a + 1, irreducible: no roots in F3)
def mul(x, y):
    p = [0]*5
    for i in range(3):
        for j in range(3): p[i+j] = (p[i+j] + x[i]*y[j]) % 3
    for d in (4, 3):  # a^3 = a + 1
        c = p[d]; p[d] = 0; p[d-3] = (p[d-3] + c) % 3; p[d-2] = (p[d-2] + c) % 3
    return tuple(p[:3])
F = list(itertools.product(range(3), repeat=3)); z = (0, 0, 0)
sq = {mul(x, x) for x in F if x != z}
chi = {x: (0 if x == z else (1 if x in sq else -1)) for x in F}
D = {}
def put(x, s): D[x] = D.get(x, 0) + s
for y in F: put((1, z, y), 1)
for y in F: put((0, y, z), 1)
for a in F:
    for b in F:
        if chi[a] and chi[b]: put((0, a, b), chi[a]*chi[b])
D = {x: s for x, s in D.items() if s}
k = len(D); s = sum(D.values())
w = cmath.exp(2j*cmath.pi/3)
vals = set()
for c0 in range(3):
    for c1 in F:
        for c2 in F:
            if c0 == 0 and c1 == z and c2 == z: continue
            t = sum(sv * w**((c0*x[0] + sum(c1[i]*x[1][i] for i in range(3)) + sum(c2[i]*x[2][i] for i in range(3))) % 3) for x, sv in D.items())
            vals.add(round(abs(t)**2, 6))
print("k", k, "s", s, "|chi(D)|^2 over nontrivial chi:", sorted(vals)[:10], "count", len(vals))
