"""N52940 (432, 418, 222) on Z2^4 x Z27, p = 7: the real-level join of join_check.py with int8 arrays."""
import math, time
import numpy as np
from join_check import orbits, enum_list, translates
v, k, lam, m, p, U, Vf = 432, 418, 222, 7, 7, [2, 2, 2, 2], [27]
s = math.isqrt(k + lam * (v - 1)); oU = math.prod(U); c = oU // 4; lamp = lam * oU // 4
els, orbs = orbits(Vf, p); N = len(els)
t = time.time()
L1 = enum_list(Vf, orbs, N, m, m * m, 0, oU // 2)
L0 = enum_list(Vf, orbs, N, s // 2, m * m + lamp, lamp, oU // 2)
C = set()
for y in L1: C |= translates(y, Vf, els)
C = np.array(sorted(C), dtype=np.int8).reshape(-1, N)
print("orbits", len(orbs), "L1", len(L1), "L0", len(L0), "cands", len(C), f"[{time.time()-t:.1f}s]", flush=True)
sols = 0; queries = 0
for y0 in L0:
    y0 = y0.astype(np.int16)
    for y1 in C.astype(np.int16):
        A = 2 * c - np.abs(y0 + y1); B = 2 * c - np.abs(y0 - y1)
        if (A < 0).any() or (B < 0).any(): continue
        queries += 1
        par = (y0 + y1) & 1
        for i2 in range(len(C)):
            y2 = C[i2].astype(np.int16)
            Sm = np.abs(y2 + C); Dm = np.abs(y2 - C)
            ok = (Sm <= A).all(axis=1) & (Dm <= B).all(axis=1) & (((y2 + C) & 1) == par).all(axis=1)
            sols += int(ok.sum())
print("queries", queries, "ordered solutions", sols, f"[{time.time()-t:.1f}s]", flush=True)
