"""R141: the examples and printed numbers of Section 4, recomputed (own code).
Usage: python examples.py <objects/O79.txt> <build/figures.tex>"""
import cmath, itertools, math, re, sys
import numpy as np

def autocorr(a):
    f = np.fft.fftn(a); return np.rint(np.fft.ifftn(f * np.conj(f)).real).astype(int)
def sds(D, k, lam):
    e = np.full(D.shape, lam); e[(0,) * D.ndim] = k
    return np.array_equal(autocorr(D), e) and set(np.unique(D)) <= {-1, 0, 1}

# Example 4.20: (9,8,-1) in Z_3^2
D = np.array([[-1, -1, 1], [-1, -1, 1], [1, 1, 0]])
assert sds(D, 8, -1)
w = cmath.exp(2j * cmath.pi / 3)
for a, b in itertools.product(range(3), repeat=2):
    if (a, b) == (0, 0): continue
    z = sum(D[x, y] * w ** (a * x + b * y) for x in range(3) for y in range(3)) / 3
    assert any(abs(z - e * w ** i) < 1e-9 for e in (1, -1) for i in range(3)), (a, b, z)
for u in [(0, 1), (1, 0), (1, 1), (1, 2)]:
    cosets = {frozenset(((x + t * u[0]) % 3, (y + t * u[1]) % 3) for t in range(3)) for x in range(3) for y in range(3)}
    assert len(cosets) == 3
    for C in cosets:
        assert len({D[p] % 3 for p in C}) > 1, (u, C)   # two coefficients not congruent mod 3
def coset(u, x):
    A = np.zeros((3, 3), int)
    for t in range(3): A[(x[0] + t * u[0]) % 3, (x[1] + t * u[1]) % 3] += 1
    return A
S = coset((0, 1), (2, 0)) + coset((1, 0), (0, 2)) - coset((1, 1), (2, 2)) - coset((1, 2), (2, 2))
assert np.array_equal(S, D), S
# is D = 3 X1 + P X2 impossible for each P?  P X2 is constant on cosets, so D mod 3 would be constant on cosets: no.
print("Example 4.20 ok")

# sharpness after Cor 4.10: G - 2[0] in Z_(2^j)
for j in range(1, 8):
    v = 2 ** j; E = np.ones(v, int); E[0] = -1
    assert sds(E, v, v - 4)
print("G - 2[0]: (2^j, 2^j, 2^j - 4), n = 4, j = 1..7 ok (j = 1 has lambda = -2)")

# Theorem 4.12 and the alternative proof
assert 5 ** 2 % 13 == 12 and 2 ** 6 % 65 == 64 and 100 % 25 == 0 and 195 // 65 == 3 and 5 * 2 > 2 * 3
assert not any(pow(2, i, 195) == 194 for i in range(1, 200))   # 2 is not self-conjugate modulo 195
# Example 4.17
assert 48 - 12 == 36 and 36 + 12 * 72 == 30 ** 2 and 2 ** 3 % 9 == 8 and (48 + 12) // 4 == 15 and 3 % 4 == 3
assert not any(pow(3, i, 8) == 7 for i in range(1, 9))          # Ma at p = 3 does not apply on Z_72 directly
# Example 4.23
assert 84 - 20 == 64 and 84 + 20 * 111 == 48 ** 2 and 48 % 16 == 0
# Example 4.25 and the Paley sets
for n, x, y, wv in [(43, 7, 1, 1), (19, 5, 2, 1), (7, 3, 1, 1), (61, 9, 4, 2)]:
    assert x * x - x * y + y * y == n
    m = x * y * (x - y); e = 0
    while m % 3 == 0: m //= 3; e += 1
    assert e == wv, (n, e)
assert 43 + 2 * 243 == 23 ** 2 and 19 + 81 == 100 and (27 - 3) // 4 + 1 == 7 and (243 - 3) // 4 + 1 == 61
print("arithmetic of Thm 4.12, Ex 4.17, 4.23, 4.25 ok")

# Paley set in GF(27): rank 3 = 2w+1; check it is a difference set (27,13,6) and the cube claim chi^3 = +-gamma or conj
# GF(27) = F_3[t]/(t^3 - t - 1)
def mul(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3): c[i + j] += a[i] * b[j]
    for d in (4, 3):      # t^3 = t + 1
        c[d - 2] += c[d]; c[d - 3] += c[d]; c[d] = 0
    return tuple(x % 3 for x in c[:3])
els = list(itertools.product(range(3), repeat=3))
sq = {mul(a, a) for a in els if any(a)}
P = np.zeros((3, 3, 3), int)
for a in sq: P[a] = 1
assert len(sq) == 13 and sds(P, 13, 6)
f = np.fft.fftn(P)
g = (3 + w) ** 3
cubes = {(round((f[i] ** 3).real, 6), round(abs((f[i] ** 3).imag), 6)) for i in els if any(i)}
print("Paley GF(27): cubes of the character values (re, |im|):", cubes, " gamma =", g)

# Figure 1 / halving: O79
lines = open(sys.argv[1]).read().split("\n")
assert lines[0].split()[0] == "C3xC3xC6"
D = np.zeros((3, 3, 6), int)
for ln in lines[1:]:
    t = ln.split()
    if t: D[int(t[0]), int(t[1]), int(t[2])] = 1 if t[3] == "+" else -1
assert sds(D, 38, 2)
sh = np.roll(D, -3, axis=2)
assert np.all((D - sh) % 2 == 0)
Z = ((D + sh) // 2)[:, :, [0, 4, 2]]   # even residues c = 0,4,2 <-> c mod 3 = 0,1,2  (K = Z_3^3)
T = ((D - sh) // 2)[:, :, [0, 4, 2]]
assert sds(Z, 10, 1) and sds(T, 9, 0) and np.all((Z == 0) | (T == 0))
mac = open(sys.argv[2]).read()
def lst(name):
    body = mac.split("figHalf" + name + "}{", 1)[1].split("}", 1)[0]
    return dict((int(a), int(b)) for a, b in re.findall("([0-9]+)/(-?[0-9]+)", body))
fz, ft = lst("Z"), lst("T")
mine_z = {9 * a + 3 * b + c: int(Z[a, b, c]) for a in range(3) for b in range(3) for c in range(3) if Z[a, b, c]}
mine_t = {9 * a + 3 * b + c: int(T[a, b, c]) for a in range(3) for b in range(3) for c in range(3) if T[a, b, c]}
print("Figure 1: Z (27,10,1), T (27,9,0), disjoint ok; macro Z equal:", fz == mine_z, " macro T equal up to sign/iso:", ft == mine_t or ft == {i: -x for i, x in mine_t.items()})
if fz != mine_z: print("  mine Z", sorted(mine_z.items())); print("  macro ", sorted(fz.items()))
if ft != mine_t: print("  mine T", sorted(mine_t.items())); print("  macro ", sorted(ft.items()))
