# N14598: owned point sets in PG(3,3); check piece 2's 20 points split into two ovoids, and that the
# 4 ovoids are the orbits of an order-10 cyclic subgroup of PGL(4,3) (Ebert's Singer partition).
import numpy as np, itertools
D = np.load("scratch/r-twins/N14598.npy")
pieces = [D[..., t::3] for t in range(3)]
F = [np.fft.fftn(p) for p in pieces]
def norm(v):
    v = tuple(int(a) % 3 for a in v); j = next(i for i in range(4) if v[i])
    return tuple((a * (1 if v[j] == 1 else 2)) % 3 for a in v)
own = {}
for idx in itertools.product(range(3), repeat=4):
    if any(idx):
        t = [t for t in range(3) if abs(F[t][idx]) > 1e-6][0]; own[norm(idx)] = t
P = {t: sorted(p for p, s in own.items() if s == t) for t in range(3)}
def collinear(a, b, c):
    M = np.array([a, b, c]) % 3
    for x in itertools.product(range(3), repeat=3):
        if any(x) and not ((np.array(x) @ M) % 3).any(): return True
    return False
pts2 = P[2]
caps = []
for S in itertools.combinations(range(20), 10):
    if 0 not in S: break
    T = [pts2[i] for i in S]
    if not any(collinear(*tr) for tr in itertools.combinations(T, 3)):
        R = [pts2[i] for i in range(20) if i not in S]
        if not any(collinear(*tr) for tr in itertools.combinations(R, 3)): caps.append((T, R))
print("splits of piece 2 into two 10-caps:", len(caps))
ovoids = [P[0], P[1]] + (list(caps[0]) if caps else [])
# search a matrix g in GL(4,3) of order dividing 20 permuting each ovoid cyclically with orbits of size 10
pts = sorted(own)
idxp = {p: i for i, p in enumerate(pts)}
found = 0
rng = np.random.default_rng(1)
# brute force over GL(4,3) is 24261120 elements; instead use the field model: Singer cycle of GF(81)
# GF(81) = GF(3)[x]/(x^4 + x + 2) (primitive? checked below)
def mulx(v):  # v = coeffs c0..c3, multiply by x mod x^4 + x + 2 (x^4 = -x - 2 = 2x + 1)
    c0, c1, c2, c3 = v
    return ((0 + c3 * 1) % 3, (c0 + c3 * 2) % 3, c1 % 3, c2 % 3)
X = np.array([mulx(e) for e in np.eye(4, dtype=int)]).T  # column j = x * e_j
v = (1, 0, 0, 0); order = None
for i in range(1, 81):
    v = mulx(v)
    if v == (1, 0, 0, 0): order = i; break
print("order of x in GF(81)*:", order)
g = np.linalg.matrix_power(X, 4) % 3  # order 20 in GF(81)*, order 10 on PG(3,3) (x^40 = -1)
orbits = []; seen = set()
for p in itertools.product(range(3), repeat=4):
    if not any(p) or norm(p) in seen: continue
    o = []; q = np.array(p)
    while norm(q) not in o: o.append(norm(q)); q = (g @ q) % 3
    seen |= set(o); orbits.append(sorted(o))
print("Singer order-10 orbit sizes:", [len(o) for o in orbits],
      "all caps:", all(not any(collinear(*tr) for tr in itertools.combinations(o, 3)) for o in orbits))
# do the owned sets come from these orbits under some linear map? test: pairwise 'line-intersection type'
# invariant: for each pair of ovoids, the number of lines meeting both in 2 points... use a cheap invariant
def secants(A, B):
    A = set(A); B = set(B); c = 0
    for a in A:
        for b in B:
            c += 1
    return c
print("owned ovoid sizes", [len(o) for o in ovoids])
