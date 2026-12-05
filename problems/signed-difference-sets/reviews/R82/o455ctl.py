"""Positive control for Angle 4 (p = 3 not self-conjugate) on O455 (315,187,43) on [3,105] = Z_3^2 x Z_35.
The channel list is replaced by O455's own four channels (all translates, all +-omega^j multiples, both Galois
conjugates); the contraction list is computed.  (a) my join (join4), (b) the ideator's nsc_join.py with chan.run
patched, must both report a passing 4-tuple."""
import sys, runpy, itertools
import numpy as np
from zp import *
import join4
from t1check import load, chans
p = 3; r = 35; v, k, lam = 315, 187, 43; n = k - lam
fac, par, D = load('O455')
Vf, dirs, X, X0d = chans(fac, D, p)          # Vf = [1, 35]
X0 = [X0d.get((0, x), 0) for x in range(r)]
s = sum(X0); print('sum X0', s)
if s < 0:
    D = {g: -c for g, c in D.items()}; Vf, dirs, X, X0d = chans(fac, D, p); X0 = [X0d.get((0, x), 0) for x in range(r)]
X0s, msz = join4.contractions(r, n, lam, abs(s))
cands = [h for h in range(r) if [X0[(x + h) % r] for x in range(r)] in X0s]
print('|M|', msz, 'contractions', len(X0s), 'translates of O455 contraction in the list:', cands)
h = cands[0]
chs = []
for L in dirs:
    Y = [canon(tuple(X[L].get((0, (x + h) % r), [0, 0, 0]))) for x in range(r)]
    chs.append(Y)
units = []
for Y in chs:
    for gal in (1, 2):
        Yg = [canon(tuple(y[(gal * i) % p] for i in range(p))) for y in Y]
        for sg in (1, -1):
            for j in range(p):
                units.append([canon(tuple(sg * t for t in shift(y, j, p))) for y in Yg])
uniq = {tuple(Y) for Y in units}
print('fake list size (about centre 0 before translation):', len(uniq))
# (a) my join with the fake list
fake_found = [(None, {x: y for x, y in enumerate(Y) if any(y)}) for Y in uniq]
join4.channels = lambda *a, **kw: (fake_found, 0, False)
join4.run(r, v, k, lam)
# (b) the ideator's nsc_join.py with chan.run patched
IDE = __import__('pathlib').Path(__file__).parents[2] / 'ideator' / 'g1e'
sys.path.insert(0, str(IDE)); import chan
fake2 = [([tuple(t - min(y) for t in y) for y in Y], (1, 0)) for Y in uniq]
chan.run = lambda o: (fake2, 0, 6, [])
sys.argv = ['nsc_join.py', 'key', str(v), str(k), str(lam), str(r), '2']
runpy.run_path(str(IDE / 'nsc_join.py'), run_name='__main__')
