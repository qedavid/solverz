"""Positive control for A2 at n = 144 (exploration). CW(10,4) and CW(13,9) by brute force; Z = CW(10,4) x CW(13,9) on
Z_10 x Z_13, T = a translate of Z with disjoint support; D(e, y) = Z(y) + (-1)^e T(y) on Z_2 x Z_10 x Z_13 (v = 260):
D D^(-1) = 2(1+h)ZZ' + 2(1-h)TT' = 144 (lambda = 0). U = Z_2 x Z_2, a = 2, j = 1 = u - a + 1: at the edge; 2 s.c. mod 65.
Check D is an SDS, A2 for all three h in U, E0/E1, and the split sizes."""
import itertools
import numpy as np
def cw(v, w):
    for supp in itertools.combinations(range(1, v), w - 1):
        supp = (0,) + supp
        for sg in itertools.product([1, -1], repeat=w - 1):
            x = np.zeros(v, dtype=np.int64); x[0] = 1; x[list(supp[1:])] = sg
            F = np.fft.fft(x); A = np.rint(np.real(np.fft.ifft(F * np.conj(F)))).astype(int)
            if A[0] == w and not A[1:].any(): return x
    return None
c10 = cw(10, 4); c13 = cw(13, 9)
print('CW(10,4)', c10, 'CW(13,9)', c13)
Z = np.zeros((2, 5, 13), dtype=np.int64)  # Z_10 = Z_2 x Z_5 via CRT
for i in range(10):
    for j in range(13): Z[i % 2, i % 5, j] = c10[i] * c13[j]
best = None
for w in itertools.product(range(2), range(5), range(13)):
    T = np.roll(Z, w, axis=(0, 1, 2))
    if not np.any((Z != 0) & (T != 0)): best = w; break
print('disjoint shift', best)
T = np.roll(Z, best, axis=(0, 1, 2))
D = np.stack([Z + T, Z - T])  # axes: h-coordinate, Z_2, Z_5, Z_13
F = np.fft.fftn(D); A = np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(int).ravel()
k = int(np.abs(D).sum()); s = int(D.sum())
print('v', D.size, 'k', k, 'peak', A[0], 'off-peak', set(A[1:].tolist()), 's', s)
lam = 0
for h in [(1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)]:
    Dh = np.roll(D, tuple(-x for x in h), axis=(0, 1, 2, 3))
    print('h', h, 'A2 congruence', bool(np.all((D - Dh) % 2 == 0)), '|supp T|', int(((D - Dh) != 0).sum()) // 2,
          'k_Z', int(((D + Dh) != 0).sum()) // 2, 'sum Z', int((D + Dh).sum()) // 4)
print('E0', lam % 2 == 0 and (k + lam) % 4 == 0, 'E1', 2 * abs(s) <= k + lam)
