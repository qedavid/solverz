"""Check the stronger Butson argument (F3) on perfect Z[i]-arrays (mu = 0, |chi(a)|^2 = n for ALL chi) with p || n.

Predictions: (B) every slice sum z_j has |z_j|^2 = 0 mod p; (C) with (S_h), every slice energy E_j = 0 mod p.
V trivial: perfect d on Z_p. V = Z_2: a = ((s+d)/2, (s-d)/2) with s, d both perfect on Z_p. Usage: python strong_check.py p R"""
import itertools, sys
from collections import defaultdict
import numpy as np

p = int(sys.argv[1]); R = int(sys.argv[2])
vals = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
cv = np.array([a + 1j * b for a, b in vals])
zeta = np.exp(2j * np.pi * np.arange(p)[:, None] * np.arange(p)[None, :] / p)
perfect = defaultdict(list)
tail = np.array(list(itertools.product(range(len(vals)), repeat=p - 1)), dtype=np.int32)
for first in range(len(vals)):
    seqs = np.concatenate([np.full((len(tail), 1), first, dtype=np.int32), tail], axis=1)
    mag = np.abs(cv[seqs] @ zeta.T) ** 2
    n = np.rint(mag[:, 0])
    good = np.all(np.abs(mag - n[:, None]) < 1e-6, axis=1) & (n % p == 0) & (n % (p * p) != 0)
    for r in np.nonzero(good)[0]:
        perfect[int(n[r])].append(tuple(vals[t] for t in seqs[r]))
nrm = lambda u: u[0] ** 2 + u[1] ** 2
# V trivial
tot = sum(len(v) for v in perfect.values())
bad_B0 = sum(1 for v in perfect.values() for d in v if any(nrm(x) % p for x in d))
print(f"p={p} R={R}: perfect sequences on Z_{p} with {p} || n: {tot} (n in {sorted(perfect)}); with some |d_j|^2 != 0 mod p: {bad_B0}")
# V = Z_2
objs = badB = badC = 0
for nn, lst in perfect.items():
    for s in lst:
        for d in lst:
            if any((s[x][0] - d[x][0]) % 2 or (s[x][1] - d[x][1]) % 2 for x in range(p)):
                continue
            a0 = [((s[x][0] + d[x][0]) // 2, (s[x][1] + d[x][1]) // 2) for x in range(p)]
            a1 = [((s[x][0] - d[x][0]) // 2, (s[x][1] - d[x][1]) // 2) for x in range(p)]
            objs += 1
            z = [(a0[j][0] + a1[j][0], a0[j][1] + a1[j][1]) for j in range(p)]
            badB += any(nrm(t) % p for t in z)
            badC += any((nrm(a0[j]) + nrm(a1[j])) % p for j in range(p))
print(f"perfect arrays on Z_{p} x Z_2 (n = 2 * n_s... same n for s and d): {objs}; violating (B): {badB}; violating (C): {badC}")
