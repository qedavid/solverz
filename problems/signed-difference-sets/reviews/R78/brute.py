"""Validation of mitm.py: brute force over all f in {0,+-1}^G (small G), count distinct images X per n."""
import sys, itertools, math, collections
import numpy as np
from mitm import cyclo_reduce
p, a = int(sys.argv[1]), int(sys.argv[2]); Vf = [int(t) for t in sys.argv[3:]]
pa = p ** a; els = list(itertools.product(*[range(f) for f in Vf])); m = len(els); v = pa * m
# faithful characters: tau^j x psi
pts = [(u, e) for e in els for u in range(pa)]
chars = []
for j in range(1, pa):
    if j % p == 0: continue
    for ch in itertools.product(*[range(f) for f in Vf]):
        chars.append([np.exp(2j * np.pi * (j * u / pa + sum(k * x / f for k, x, f in zip(ch, e, Vf)))) for (u, e) in pts])
C = np.array(chars).T          # (v, nchars)
vals = np.array([0, 1, -1])
res = collections.defaultdict(set)
B = 3 ** 10 if v > 10 else 3 ** v
head = v - (10 if v > 10 else v)
lowgrid = np.array(list(itertools.product((0, 1, -1), repeat=v - head)))     # (B, v-head)
for hi in itertools.product((0, 1, -1), repeat=head):
    F = np.hstack([np.tile(np.array(hi), (len(lowgrid), 1)), lowgrid])
    S = np.abs(F @ C) ** 2
    nn = np.rint(S[:, 0])
    good = np.all(np.abs(S - nn[:, None]) < 1e-6, axis=1) & (nn > 0)
    for i in np.nonzero(good)[0]:
        f = F[i]
        X = tuple(cyclo_reduce([f[vi * pa + u] for u in range(pa)], pa, p) for vi in range(m))
        res[int(nn[i])].add(X)
for n in sorted(res): print('n=%d distinct X: %d' % (n, len(res[n])))
