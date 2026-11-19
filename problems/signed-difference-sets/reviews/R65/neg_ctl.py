"""H93 negative controls: the checkers of ctl_sets.py must refuse broken inputs (one sign flipped, one entry moved)."""
import numpy as np
from sdslib import *
from ctl_sets import inertia_test
for name, dims, v, k, lam, D in load_objects():
    if name not in ('O108.txt', 'O214.txt'): continue
    n = k - lam; T = sorted((Dp(exponent(dims), list(factor(n))[0])) - {1})
    for kind in ('flip', 'move'):
        B = D.copy(); nz = np.flatnonzero(B); z = np.flatnonzero(B == 0)
        if kind == 'flip': B.flat[nz[3]] *= -1
        else: B.flat[z[0]] = B.flat[nz[3]]; B.flat[nz[3]] = 0
        Bt = mult(B, T[0]); F = autocorr(Bt, B) - lam
        okG = np.abs(np.abs(np.fft.fftn(F)) - n).max() < 1e-6
        p = list(factor(n))[0]
        print(name, kind, 'is_sds', is_sds(B, k, lam), 'thmG passes', okG, 'inertia found', inertia_test(B, dims, p, n))
