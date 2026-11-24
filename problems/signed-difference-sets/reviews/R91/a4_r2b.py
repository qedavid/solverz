"""a4_r2 with pruning: each of A, B, C must satisfy |Z1| + |X| <= 4 pointwise (average of two sign patterns), then the full test."""
import sys, math
import numpy as np
from a4_engine import vec_list
name, N, p, m, lam, v = sys.argv[1], *map(int, sys.argv[2:])
n = 4 * m * m; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
L1 = vec_list(N, p, 4, m * m, lam * 2, [s // 2]); Lk = vec_list(N, p, 4, m * m, 0, [m, -m])
T = np.array([np.roll(z, c) for z in Lk for c in range(N)])
joins = 0
for z1 in L1:
    Tc = T[np.all(np.abs(z1)[None, :] + np.abs(T) <= 4, axis=1)]
    for a in Tc:
        for b in Tc:
            ok = np.ones(len(Tc), dtype=bool)
            for e1 in (1, -1):
                for e2 in (1, -1):
                    S = (z1 + e1 * a + e2 * b)[None, :] + e1 * e2 * Tc
                    ok &= np.all((S % 2 == 0) & (np.abs(S) <= 4), axis=1)
            joins += int(ok.sum())
    print(name, 'Z1 done, compatible translates', len(Tc), 'joins so far', joins, flush=True)
print(name, '|L1|', len(L1), '|Lk|', len(Lk), 'joins', joins, flush=True)
