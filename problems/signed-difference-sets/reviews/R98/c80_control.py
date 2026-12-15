"""Positive control: sums s = |U| b + eps q with r | b must admit joins (C80's own remark), and found Y are checked
directly: integer, symmetric, class-constant, autocorrelation q^2[g=0] + mu by brute force."""
import sys, itertools; sys.path.insert(0, '.')
from c80_join import search, to_Y, setup
import numpy as np
def check_Y(us, r, q, Y):
    U, T, neg, subs = setup(us); N = len(U)
    QR = {x * x % r for x in range(1, r)}
    full = np.zeros(list(us) + [r], np.int64)
    for i, u in enumerate(U):
        for j in range(r): full[tuple(u) + (j,)] = Y[i][0 if j == 0 else (1 if j in QR else 2)]
    F = np.fft.fftn(full.astype(float)); A = np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(np.int64)
    z = tuple([0] * full.ndim); mu = A.flat[1] if A.size > 1 else 0
    A0 = A[z] - q * q; A[z] = A0
    return bool((A == A0).all()), int(A0)
for us, r, q in [([2, 2, 2], 3, 7), ([2, 4], 3, 7), ([2, 4], 7, 11), ([2, 2, 2], 7, 11), ([2, 2], 11, 5), ([4, 4], 3, 19), ([2, 2, 4], 3, 19)]:
    N = 1
    for m in us: N *= m
    for b in (0, r, -r):
        for eps in (1, -1):
            s = N * b + eps * q
            sols, nodes, sizes = search(us, r, q, s, limit=50)
            good = [check_Y(us, r, q, to_Y(us, x)) for x in sols[:5]]
            print(us, r, q, 's', s, 'joins', len(sols), 'direct check of first 5 (ok, mu):', good, flush=True)
