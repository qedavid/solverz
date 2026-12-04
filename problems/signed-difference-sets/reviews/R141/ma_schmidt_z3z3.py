"""R141: on Z_3^2, is every z in Z[G] with 3 | chi(z) for all chi != chi_0 an integer combination of cosets of the
four subgroups of order 3 (the conclusion of Ma-Schmidt's Lemma 3.2 with integer X_U)?  Both lattices contain 3 Z[G]
(3[0] = sum_U U - G), so compare them modulo 3."""
import cmath, itertools
import numpy as np
w = cmath.exp(2j * cmath.pi / 3)
pts = list(itertools.product(range(3), repeat=2))
chars = [np.array([w ** (a * x + b * y) for x, y in pts]) for a, b in pts if (a, b) != (0, 0)]
def in_Zw(z):  # z / 3 in Z[w]?  z = A + B w  ->  B = 2 im / sqrt3, A = re + B / 2
    B = 2 * z.imag / 3 ** .5; A = z.real + B / 2
    return abs(A / 3 - round(A / 3)) < 1e-9 and abs(B / 3 - round(B / 3)) < 1e-9
L1 = {v for v in itertools.product(range(3), repeat=9) if all(in_Zw(np.dot(c, v)) for c in chars)}
gens = []
for u in [(0, 1), (1, 0), (1, 1), (1, 2)]:
    for x in pts:
        g = [0] * 9
        for t in range(3): g[pts.index(((x[0] + t * u[0]) % 3, (x[1] + t * u[1]) % 3))] = 1
        gens.append(tuple(g))
L2 = {tuple([0] * 9)}
for g in set(gens):
    L2 = {tuple((a + m * b) % 3 for a, b in zip(v, g)) for v in L2 for m in range(3)}
print("classes mod 3: divisibility lattice", len(L1), " coset lattice", len(L2), " equal:", L1 == L2)
