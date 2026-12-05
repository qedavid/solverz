"""Positive controls with V = 1 (stored sets of G2's shape): both order-8 joins must be alive, and M4 must not kill."""
import math, numpy as np
from angle1 import L0_list, L1_list, join222, m4_predict
from angle2 import run
for name, nU, k, lam, m, r3 in (("O126 Z8xZ8", 64, 46, 10, 3, False), ("O405 Z2^2xZ8^2", 256, 154, 54, 5, True),
                                ("O406 Z4xZ8^2", 256, 154, 54, 5, True), ("O418 Z2^2xZ8^2", 256, 174, 74, 5, True)):
    s = math.isqrt(4 * m * m + lam * nU)
    L0 = L0_list(1, m, m, s // 2, lam * nU // 4, nU // 2)
    _, T = L1_list(1, m, m); T = T + [-Y for Y in T]
    out = [name, 's/2=%d' % (s // 2), 'L0=%s' % [int(Y[0]) for Y in L0]]
    if r3:
        for Y0 in L0:
            out.append('Z2^3 box: %s, M4: %s' % ('alive' if join222(Y0, T, box=nU // 8, k=k)[0] else 'DEAD', m4_predict(Y0, T)))
    rr = run(1, m, m, nU, k, lam); out.append('Z4xZ2: %s' % ('alive' if rr['alive'] else 'DEAD'))
    print(' | '.join(out), flush=True)
