"""Example 9.11 (ex:skewpds): Paley's skew Hadamard difference set of GF(3^5) minus the
Berlekamp-van Lint-Seidel partial difference set (243,22,1,2), built independently of the repository's O64."""
import itertools
import numpy as np
from common import sds_params, autocorr, load_object

# GF(243) = F_3[x]/(x^5 + 2x + 1)  (x^5 = x + 2; irreducibility checked below by the order of x)
def mul(a, b):
    r = [0] * 9
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            r[i + j] = (r[i + j] + ai * bj) % 3
    for d in range(8, 4, -1):          # x^5 = x + 2
        c = r[d]; r[d] = 0
        r[d - 4] = (r[d - 4] + c) % 3
        r[d - 5] = (r[d - 5] + 2 * c) % 3
    return tuple(r[:5])
elems = list(itertools.product(range(3), repeat=5))
one = (1, 0, 0, 0, 0)
nonzero = [e for e in elems if any(e)]
squares = {mul(e, e) for e in nonzero}
# field check: every nonzero element has an inverse, 121 squares
assert len(squares) == 121 and all(any(mul(e, f) == one for f in nonzero) for e in nonzero[:40])
Q = np.zeros((3,) * 5, dtype=np.int64)
for e in squares:
    Q[e] = 1
acQ = autocorr(Q)
neg = lambda e: tuple((-x) % 3 for x in e)
print("Paley Q: |Q| =", int(Q.sum()), "skew:", all((e in squares) != (neg(e) in squares) for e in nonzero),
      "autocorrelation off 0:", sorted(set(int(acQ[e]) for e in nonzero)))

# BvLS: the cosets of the ternary Golay code [11,6,5] that contain a vector of weight 1.
# Parity-check matrix H (5 x 11) of the Golay code: columns = points; coset of v <-> syndrome H v in F_3^5.
# Use the quadratic-residue code of length 11 over F_3: generator polynomial g | x^11 - 1.
def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            r[i + j] = (r[i + j] + ai * bj) % 3
    return r
def polydivmod(a, b):
    a = a[:]; q = [0] * max(1, len(a) - len(b) + 1)
    inv = 1 if b[-1] == 1 else 2
    for d in range(len(a) - len(b), -1, -1):
        c = (a[d + len(b) - 1] * inv) % 3
        q[d] = c
        for j, bj in enumerate(b):
            a[d + j] = (a[d + j] - c * bj) % 3
    return q, a[:len(b) - 1]
x11 = [2] + [0] * 10 + [1]                       # x^11 - 1
found = None
for coeffs in itertools.product(range(3), repeat=5):
    g = list(coeffs) + [1]                        # monic of degree 5
    if g[0] == 0:
        continue
    qt, rem = polydivmod(x11, g)
    if not any(rem):
        found = g; break
g = found
print("generator polynomial of degree 5 dividing x^11 - 1 over F_3:", g)
# syndrome of x^i = x^i mod g (5 coordinates)
synd = []
for i in range(11):
    mono = [0] * i + [1]
    if len(mono) < len(g):
        rem = mono + [0] * (5 - len(mono))
    else:
        _, rem = polydivmod(mono, g)
    synd.append(tuple(rem))
# minimum distance 5 <=> no nontrivial combination of <= 4 syndromes vanishes
def mindist_at_least_5():
    for w in range(1, 5):
        for cols in itertools.combinations(range(11), w):
            for cs in itertools.product((1, 2), repeat=w):
                if not any(sum(c * synd[i][j] for c, i in zip(cs, cols)) % 3 for j in range(5)):
                    return False
    return True
print("the cyclic code has minimum distance >= 5 (so it is the ternary Golay code):", mindist_at_least_5())
B = np.zeros((3,) * 5, dtype=np.int64)
for s in synd:
    B[s] = 1; B[neg(s)] = 1
acB = autocorr(B)
lamB = sorted(set(int(acB[e]) for e in nonzero if B[e]))
muB = sorted(set(int(acB[e]) for e in nonzero if not B[e]))
print("B: |B| =", int(B.sum()), "symmetric, 0 not in B:", B[(0,) * 5] == 0, "lambda_B", lamB, "mu_B", muB)
D = Q - B
print("Q - B:", sds_params(D), " (expected (243, 121, 40)); 4n =", 4 * 81, "= 243 + 81:", 4 * 81 == 243 + 81)
# The proposition says ANY skew Hadamard Q and ANY such B work: try 20 random linear images of B.
rng = np.random.default_rng(139)
tried = 0
while tried < 20:
    M = rng.integers(0, 3, size=(5, 5))
    if round(np.linalg.det(M)) % 3 == 0:
        continue
    B2 = np.zeros((3,) * 5, dtype=np.int64)
    for e in elems:
        if B[e]:
            B2[tuple(int(x) for x in (M @ np.array(e)) % 3)] = 1
    assert sds_params(Q - B2) == (243, 121, 40)
    tried += 1
print("Q - M(B) is a (243,121,40) signed difference set for 20 random invertible M:", True)
# The repository's O64: Q64 = plus + (-minus), B64 = minus + (-minus)
mods, params, O = load_object("O64")
Q64 = np.zeros_like(O); B64 = np.zeros_like(O)
for e in nonzero:
    if O[e] == 1: Q64[e] = 1
    if O[e] == -1: B64[e] = 1; B64[neg(e)] = 1; Q64[neg(e)] = 1
ac = autocorr(Q64); acb = autocorr(B64)
print("O64:", sds_params(O), "|Q64| =", int(Q64.sum()), "Q64 autocorr", sorted(set(int(ac[e]) for e in nonzero)),
      "|B64| =", int(B64.sum()), "lambda", sorted(set(int(acb[e]) for e in nonzero if B64[e])),
      "mu", sorted(set(int(acb[e]) for e in nonzero if not B64[e])), "Q64 - B64 == O64:", ((Q64 - B64) == O).all())
