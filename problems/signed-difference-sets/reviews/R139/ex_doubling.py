"""Example 9.9 (ex:doubling): the printed Z and T in Z_3^3, and the doubled set in Z_2 x Z_3^3."""
import itertools
import numpy as np
from common import sds_params, autocorr, autocorr_direct, load_object

def piece(plus, minus):
    a = np.zeros((3, 3, 3), dtype=np.int64)
    for s in plus.split():
        a[tuple(int(c) for c in s)] = 1
    for s in minus.split():
        assert a[tuple(int(c) for c in s)] == 0
        a[tuple(int(c) for c in s)] = -1
    return a

Z = piece("000 120 121 210 212 220 221 222", "122 211")
T = piece("001 002 010 012 100 110", "011 020 201")
print("Z params", sds_params(Z), " T params", sds_params(T))
print("disjoint supports:", not np.any((Z != 0) & (T != 0)))
assert (autocorr(Z) == autocorr_direct(Z)).all() and (autocorr(T) == autocorr_direct(T)).all()
D = np.stack([Z + T, Z - T])            # Z_2 x Z_3^3
print("D in Z2 x Z3^3:", sds_params(D))
# the same set in Z_3 x Z_3 x Z_6 via Z_6 = Z_2 x Z_3, c6 -> (c6 mod 2, c6 mod 3)
E = np.zeros((3, 3, 6), dtype=np.int64)
for a, b, c in itertools.product(range(3), range(3), range(6)):
    E[a, b, c] = D[c % 2, a, b, c % 3]
print("D in Z3 x Z3 x Z6:", sds_params(E))
mods, params, O = load_object("O79")
print("O79", mods, params, sds_params(O), "equal to the example's set under c6 -> (c mod 2, c mod 3):", (O == E).all())
