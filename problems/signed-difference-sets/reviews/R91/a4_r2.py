"""Angle 4 at r = 2 (K = Z2^2): W(k, y) = (Z1 + e1 A + e2 B + e1 e2 C)/2 must be an integer in [-2, 2] for all signs e1, e2,
with Z1 in L1 (centre 0), A, B, C translates of elements of Lk (both signs in Lk). Counts all joins."""
import sys, math
import numpy as np
from a4_engine import vec_list
name, N, p, m, lam, v = sys.argv[1], *map(int, sys.argv[2:])
n = 4 * m * m; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
L1 = vec_list(N, p, 4, m * m, lam * 2, [s // 2]); Lk = vec_list(N, p, 4, m * m, 0, [m, -m])
T = np.array([np.roll(z, c) for z in Lk for c in range(N)])          # all translates
print(name, '|L1|', len(L1), '|Lk|', len(Lk), 'translates', len(T), flush=True)
joins = 0
for z1 in L1:
    for a in T:
        # pairwise necessary: |Z1 + e1 A| <= 4 + 2*4? use exact check at the end; prune with parity of Z1 + A + B + C later
        for b in T:
            P = [z1 + e1 * a + e2 * b for e1 in (1, -1) for e2 in (1, -1)]
            E = [e1 * e2 for e1 in (1, -1) for e2 in (1, -1)]
            ok = np.ones(len(T), dtype=bool)
            for Pi, ei in zip(P, E):
                S = Pi[None, :] + ei * T
                ok &= np.all((S % 2 == 0) & (np.abs(S) <= 4), axis=1)
                if not ok.any(): break
            joins += int(ok.sum())
print(name, 'joins', joins, flush=True)
