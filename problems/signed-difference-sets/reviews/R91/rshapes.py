"""All R on Z4 x Z3 with R(y) = R(y+h) mod 4 (h = (2,0)), R(y) + R(y+h) = 4 delta_0(ybar), sum R^2 = 16; which satisfy
R R^(-1) = 16 and R^(t) R = 16 (t = -1 on Z4, 1 on Z3)."""
import itertools, numpy as np
q = 3; pairs = [(i, x) for i in range(2) for x in range(q)]
sols = []
for vals in itertools.product(range(-4, 5), repeat=len(pairs)):
    R = np.zeros((4, q), int)
    for (i, x), a in zip(pairs, vals):
        tot = 4 if (i, x) == (0, 0) else 0
        R[i, x] = a; R[i + 2, x] = tot - a
    if (R ** 2).sum() != 16 or np.any((R[:2] - R[2:]) % 4): continue
    sols.append(R)
def conv(A, B): return np.rint(np.real(np.fft.ifft2(np.fft.fft2(A) * np.fft.fft2(B)))).astype(int)
d16 = np.zeros((4, q), int); d16[0, 0] = 16
for R in sols:
    Rinv = R[[(-i) % 4 for i in range(4)]][:, [(-x) % q for x in range(q)]]
    Rt = R[[(-i) % 4 for i in range(4)]]
    print(R.T.tolist(), 'RR^-1=16:', np.array_equal(conv(R, Rinv), d16), ' R^t R=16:', np.array_equal(conv(Rt, R), d16))
