"""Positive control for B2/B3 + the orbit normal form: W = Z - D_0 read off the N19854 set (O447)."""
import numpy as np
from twist import load, OBJ
Vf, v, k, lam, D = load(OBJ + 'O447.txt')
S = np.zeros((3, 91), dtype=int)
for x in range(273): S[x % 3, x % 91] = D[x]
print('D_1 == D_2:', np.array_equal(S[1], S[2]))
Z, D0 = S[1], S[0]; W = Z - D0
ac = [int((W * np.roll(W, -d)).sum()) for d in range(91)]
print('max |W|', np.abs(W).max(), 'sum W', W.sum(), 'WW* = 81 delta:', ac[0] == 81 and all(a == 0 for a in ac[1:]))
c = [(Z == 0) & (D0 != 0), (Z != 0) & (D0 == 0), (Z == D0) & (Z != 0), (Z == -D0) & (Z != 0)]
c1, c2, c3, c4 = [int(t.sum()) for t in c]
print('c1..c4', c1, c2, c3, c4, 'n = c1+c2+4c4:', c1 + c2 + 4 * c4, 'lambda = (p-2)c2 + p c3 + (p-4) c4:', c2 + 3 * c3 - c4)
M = sorted({pow(3, j, 91) for j in range(12)})
fixed = [h for h in range(91) if all(np.array_equal(np.roll(W, h)[[(t * y) % 91 for y in range(91)]], np.roll(W, h)) for t in M)]
print('|M| =', len(M), 'translates of W fixed by M:', fixed)
