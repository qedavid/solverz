"""Kill test for A2 on Z_9 x Z_4 (all odd n up to the Parseval bound): A = x0 + x2, C = x0 - x2, B = x1 + x3,
E = x1 - x3; psi_s(X) = A + B, A - B, C + iE, C - iE. Join (x0,x2) and (x1,x3) on exact N(A) + N(B) = n,
N(C) + N(E) = n, then check every faithful character; confinement tested on a preimage f. Own code."""
import itertools, math, sys, time, collections
import numpy as np
from mitm import setup, cyclo_reduce, confined
p, a = 3, 2; pa = 9; phi = 6
X, imgs, units, E, N = setup(pa, p)
Xa = np.array(X, dtype=np.int64)                 # (M, 6)
M = len(X)
# bilinear tensor: N(y)_k = sum_ab y_a y_b T[a,b,k]
T = np.zeros((phi, phi, phi), dtype=np.int64)
for aa in range(phi):
    for bb in range(phi):
        c = [0] * pa; c[(aa - bb) % pa] = 1
        T[aa, bb] = cyclo_reduce(c, pa, p)
def normx(Y): return np.einsum('ra,rb,abk->rk', Y, Y, T)
z = np.exp(2j * np.pi * np.arange(pa) / pa)
EMB = np.array([[z[(j * c) % pa] for j in units] for c in range(phi)])   # (6, 6)
els = [(0,), (1,), (2,), (3,)]
from rowcheck import fac, order, gen_sub
def Fof(n):
    w = 4; I = {t for t in range(1, pa) if t % p}
    n1 = n
    while n1 % 3 == 0: n1 //= 3
    for q in fac(n1): I &= gen_sub([pow(q, order(q, w), pa)], pa)
    return 3 if 4 in I else 9
nmax = int(36 * 36 / 24)
import sys as _s
NS = [int(x) for x in _s.argv[1:]] or list(range(1, nmax + 1, 2))
PAIRCAP = 3_000_000
for n in NS:
    t0 = time.time()
    F = Fof(n)
    if F == pa: print('n=%d F=9 skipped' % n, flush=True); continue
    ok = np.nonzero(np.all(np.abs(E) ** 2 <= n + 1e-6, axis=1))[0]
    # pairs (x0, x2) -> keys (N(A), N(C)); store by key
    def pairs():
        D = collections.defaultdict(list)
        for i in ok:
            Y0 = Xa[i][None, :] + Xa[ok]; Y1 = Xa[i][None, :] - Xa[ok]
            e0 = np.abs(Y0 @ EMB) ** 2; e1 = np.abs(Y1 @ EMB) ** 2
            good = np.nonzero(np.all(e0 <= n + 1e-6, axis=1) & np.all(e1 <= n + 1e-6, axis=1))[0]
            if len(good) == 0: continue
            NA = normx(Y0[good]); NC = normx(Y1[good])
            for g, na, nc in zip(good, NA, NC):
                D[(tuple(na), tuple(nc))].append((i, ok[g]))
            pairs.cnt += len(good)
            if pairs.cnt > PAIRCAP: return None
        return D
    pairs.cnt = 0
    P = pairs()
    if P is None: print('n=%d F=%d CUT at %d pairs' % (n, F, PAIRCAP), flush=True); continue
    tgt = np.zeros(phi, dtype=np.int64); tgt[0] = n
    sols = []
    for (na, nc), L1 in P.items():
        key2 = (tuple(tgt - np.array(na)), tuple(tgt - np.array(nc)))
        if key2 not in P: continue
        L2 = P[key2]
        A1 = np.array(L1); A2 = np.array(L2)
        eA = (Xa[A1[:, 0]] + Xa[A1[:, 1]]) @ EMB; eC = (Xa[A1[:, 0]] - Xa[A1[:, 1]]) @ EMB
        eB = (Xa[A2[:, 0]] + Xa[A2[:, 1]]) @ EMB; eE = (Xa[A2[:, 0]] - Xa[A2[:, 1]]) @ EMB
        for r in range(len(A1)):
            vals = [eA[r][None] + eB, eA[r][None] - eB, eC[r][None] + 1j * eE, eC[r][None] - 1j * eE]
            good = np.ones(len(A2), dtype=bool)
            for vv in vals: good &= np.all(np.abs(np.abs(vv) ** 2 - n) < 1e-6, axis=1)
            for s in np.nonzero(good)[0]:
                sols.append((A1[r][0], A2[s][0], A1[r][1], A2[s][1]))     # x0, x1, x2, x3
    nconf = 0
    for s in sols:
        f = {}
        for vi, el in enumerate(els):
            pre = imgs[X[s[vi]]]
            for u in range(pa): f[(u, el)] = pre[u]
        nconf += confined(f, pa, p, F, els, [4]) if F < pa else 0
    print('Z_9 x Z_4 n=%d F=%d images %d pairs-keys %d: %d X, confined %s (%.0fs)' % (n, F, len(ok), len(P), len(sols), nconf if F < pa else 'n/a', time.time() - t0), flush=True)
