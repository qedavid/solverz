"""(Z11, m = 9): M4's class hypothesis and a box-free Z2^3 join solution whose Y_0 violates the +-L + 2jL' form."""
import itertools, collections
import numpy as np
from angle1 import L1_list, L0_list, autoc, m4_predict
q, p, m = 11, 3, 9
base, T = L1_list(q, p, m)
Td = {}
for Y in T: Td[Y.tobytes()] = Y; Td[(-Y).tobytes()] = -Y
T = list(Td.values())
byc = collections.defaultdict(list)
for Y in T: byc[tuple(Y % 2)].append(Y)
bad = [(k, v) for k, v in byc.items() if not (len(v) == 2 and (v[0] == -v[1]).all())]
print('L1(9) shapes centred at 0:', [list(Y[[0, 1, 2]]) for Y in base])
print('classes', len(byc), 'classes not of the form {L, -L}:', len(bad))
k, v = bad[0]; print(' e.g. class', k, '->', [list(Y) for Y in v][:4])
# N34248 (352, 334, 10), U = Z2^5: s/2, mu = lam |U| / 4, box |U|/2
Y0 = np.array([11] + [2] * 10)
print('Y0 = 11[0] + 2(V - [0]); autocorrelation', list(autoc(Y0))[:3], 'sum', Y0.sum(), '; M4 (+-L + 2jL\') predicts:', m4_predict(Y0, T))
taus = range(1, 8)
sign = lambda t, e: (-1) ** bin(t & e).count('1')
y0 = Y0 % 2
for Ys in itertools.product(*[byc.get(tuple((y0 + 0) % 2), [])] * 1):
    pass
# search: linear f with y_tau = y0 + f(tau) in classes; all signs/elements; first solution
keys = list(byc)
found = None
for c1, c2, c4 in itertools.product(keys, repeat=3):
    f = {b: (np.array(c) - y0) % 2 for b, c in ((1, c1), (2, c2), (4, c4))}
    cls = {}
    for t in taus:
        fv = sum(f[b] for b in (1, 2, 4) if t & b) % 2
        key = tuple((y0 + fv) % 2)
        if key not in byc: break
        cls[t] = key
    else:
        for choice in itertools.product(*[byc[cls[t]] for t in taus]):
            Ys = {0: Y0, **dict(zip(taus, choice))}
            if all(not (sum(sign(t, e) * Ys[t] for t in range(8)) % 4).any() for e in range(8)):
                found = Ys; break
    if found: break
if found:
    print('box-free Z2^3 solution (Y_tau as vectors on Z11, tau = 1..7):')
    for t in taus: print('  tau', t, list(found[t]), 'autoc ok:', (autoc(found[t])[1:] == 0).all())
    for e in range(8): print('  W(e=%d) =' % e, list(sum(sign(t, e) * found[t] for t in range(8)) // 4))
