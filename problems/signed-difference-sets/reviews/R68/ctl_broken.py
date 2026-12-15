"""Broken controls: (1) a dropped value must lose solutions; (2) a mutated SDS must be refused by is_sds."""
import numpy as np, sct
dims, k, lam = [4, 4], 6, 2
full, _ = sct.run(dims, k, lam, lambda w: sct.rigid_list(w, 2), log=None)
drop, _ = sct.run(dims, k, lam, lambda w: sct.rigid_list(w, 2)[:-1] if w == 4 else sct.rigid_list(w, 2), log=None)
print('full', len(full), 'one value dropped at w=4', len(drop))
D = full[0].copy(); print('is_sds(orig)', sct.is_sds(D, dims, k, lam))
for i in range(16):
    for val in (-1, 0, 1):
        if D[i] != val:
            E = D.copy(); E[i] = val; assert not sct.is_sds(E, dims, k, lam)
print('all 32 single-entry mutations refused')
