import os, sys; D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
import site; sys.path.append(site.getusersitepackages())
import numpy as np, itertools
# re-implement load of walsh from gokanakonda without running it
src = open(os.path.join(D, 'gokanakonda.py'), encoding='utf-8').read()
ns = {'__file__': os.path.join(D, 'gokanakonda.py')}; exec(src.split('wrows = []')[0], ns)
t = open(os.path.join(D, 'raw/gokanakonda/repo/results/complement_minus_origin_q32.txt'), encoding='utf-8').read().split()
v, k, lam = map(int, t[:3]); c = np.array(list(map(int, t[3:])))
print('as given', ns['check_2group'](v, k, lam, c))
i = int(np.nonzero(c)[0][5]); c2 = c.copy(); c2[i] = -c2[i]; print('one sign flipped', ns['check_2group'](v, k, lam, c2))
j = int(np.nonzero(c == 0)[0][0]); c3 = c.copy(); c3[i] = 0; c3[j] = 1; print('one point moved', ns['check_2group'](v, k, lam, c3))
# brute-force cross-check of walsh on a random vector of length 64
rng = np.random.default_rng(1); r = rng.integers(-1, 2, 64)
bf = [sum(int(r[x]) * int(r[x ^ g]) for x in range(64)) for g in range(64)]
print('walsh vs brute force on random v=64:', list(ns['walsh_auto'](r)) == bf)
