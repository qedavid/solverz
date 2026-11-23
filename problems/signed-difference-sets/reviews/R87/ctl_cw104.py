"""Positive controls on V = Z13 (q = 13, p = 3, m = 3, lambda = 0): (a) R80's CW(52, 36) on Z4 x Z13 (rebuilt here from
my own list, gw52.py's construction), embedded as D x [0] in Z4 x Z2 x Z13: every object must be a CW, its six
channels must lie in angle2's lists, and angle2's join must be alive; (b) (1 + a + b - ab) x CW(13, 9) on Z2^2 x Z13,
embedded in Z2^3 x Z13: angle1's boxed Z2^3 join must be alive and contain its channels."""
import numpy as np, itertools
from angle1 import L1_list, L0_list, join222
from angle2 import gauss_list, run
q, p, m = 13, 3, 3
base, T = L1_list(q, p, m); T = list({Y.tobytes(): Y for Y in T + [-Y for Y in T]}.values())
L1c = [Y for Y in base if Y.sum() == 3]
objs = set()
for Y0 in L1c:
    for Ys in T:
        if np.any((Y0 - Ys) % 2): continue
        a = (Y0 - Ys) // 2; b = (Y0 + Ys) // 2
        if np.abs(a).max() > 1: continue
        for Tt in T:
            if np.abs(b + Tt).max() <= 1 and np.abs(b - Tt).max() <= 1:
                objs.add(np.array([b + Tt, a, b - Tt, a]).tobytes())
def is_cw(W):
    F = np.fft.fft2(W); ac = np.real(np.fft.ifft2(F * np.conj(F))).round()
    return ac[0, 0] == 36 and np.count_nonzero(ac) == 1
Ts = {tuple(Y) for Y in T}
L0 = L0_list(q, p, m, 3, 0, 4)
T4 = {tuple(A) + tuple(B) for A, B in gauss_list(q, p, m, 2)[3]}
cnt = {'objects': 0, 'cw': 0, 'in lists': 0}
for ob in objs:
    W4 = np.frombuffer(ob, dtype=np.int64).reshape(4, q); cnt['objects'] += 1
    cnt['cw'] += is_cw(W4)
    W = np.zeros((4, 2, q), dtype=np.int64); W[:, 0, :] = W4  # D x [0]
    ch = {(ta, tb): sum((1j ** (ta * i)) * ((-1) ** (tb * j)) * W[i, j] for i in range(4) for j in range(2)) / 2 for ta in range(4) for tb in range(2)}
    Y00 = np.real(ch[(0, 0)]).round().astype(np.int64)
    ok = False
    for c0 in range(q):
        if not any((np.roll(Y00, -c0) == Y).all() for Y in L0): continue
        good = all(tuple(np.roll(np.real(ch[k]).round().astype(np.int64), -c0)) in Ts for k in ((2, 0), (0, 1), (2, 1)))
        for k in ((1, 0), (1, 1)):
            A = np.roll(np.real(ch[k]).round().astype(np.int64), -c0); B = np.roll(np.imag(ch[k]).round().astype(np.int64), -c0)
            good &= (tuple(A) + tuple(B)) in T4 or (tuple(A) + tuple(-B)) in T4
        ok |= good
    cnt['in lists'] += ok
print('(a) R80-type CW(52,36) on Z4 x Z13 embedded in Z4 x Z2 x Z13:', cnt)
print('    angle2 join (13, 3, 3, |U| = 8, k = 36, lambda = 0):', {k: v for k, v in run(q, p, m, 8, 36, 0).items() if k in ('alive', 'L0', 'T', 'T4')})
cw13 = [Y for Y in T if np.abs(Y).max() <= 1]
print('(b) CW(13, 9) in my list:', len(cw13))
Y = [Z for Z in cw13 if Z.sum() == 3][0]
A = {(0, 0): 1, (1, 0): 1, (0, 1): 1, (1, 1): -1}
D = np.zeros((2, 2, 2, q), dtype=np.int64)
for (x, y), e in A.items(): D[x, y, 0] = e * Y
chans = {}
for t in range(8):
    tau = [(t >> i) & 1 for i in range(3)]
    chans[t] = sum((-1) ** (tau[0] * x + tau[1] * y + tau[2] * z) * D[x, y, z] for x in range(2) for y in range(2) for z in range(2)) // 2
c0 = [c for c in range(q) if any((np.roll(chans[0], -c) == Y0).all() for Y0 in L0)]
print('    Y0 centred in L0:', bool(c0), '; channels in T:', all(tuple(np.roll(chans[t], -c0[0])) in Ts for t in range(1, 8)))
Y0c = np.roll(chans[0], -c0[0])
print('    angle1 boxed Z2^3 join (|U| = 8, box 1, k = 36) at this Y0:', 'alive' if join222(Y0c, T, box=1, k=36)[0] else 'DEAD')
