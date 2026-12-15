"""Test (S_h) on Z[w]-valued a: Z_p x Z_2 -> Z[w] (w = exp(2 pi i/3)) with flat spectrum and p || n.

Same reduction as slice_h_z5z2.py: s = a0 + a1 flat off 0, d = a0 - a1 perfect, s = d mod 2. Exact arithmetic on pairs
(a, b) = a + b w. Usage: python slice_h_eis.py p R [broken]
"""
import itertools, sys
from collections import defaultdict
import numpy as np

p = int(sys.argv[1]); R = int(sys.argv[2]); broken = len(sys.argv) > 3
w = np.exp(2j * np.pi / 3)
pairs = [(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
vals = np.array([a + b * w for a, b in pairs])
B = len(vals)
zeta = np.exp(2j * np.pi * np.arange(p)[:, None] * np.arange(p)[None, :] / p)

def mul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

def conj(u):
    return (u[0] - u[1], -u[1])

def add(u, v):
    return (u[0] + v[0], u[1] + v[1])

sds_like = defaultdict(list); perfect = defaultdict(list)
tail = np.array(list(itertools.product(range(B), repeat=p - 1)), dtype=np.int32)
for first in range(B):
    seqs = np.concatenate([np.full((len(tail), 1), first, dtype=np.int32), tail], axis=1)
    mag = np.abs(vals[seqs] @ zeta.T) ** 2
    n = np.rint(mag[:, 1])
    good = np.all(np.abs(mag[:, 1:] - n[:, None]) < 1e-6, axis=1) & (n % p == 0) & (n % (p * p) != 0) & (n > 0)
    for r in np.nonzero(good)[0]:
        s = tuple(pairs[t] for t in seqs[r]); nn = int(n[r])
        sds_like[nn].append(s)
        if abs(mag[r, 0] - nn) < 1e-6:
            perfect[nn].append(s)

objects = viol = efail = 0
for nn in sorted(perfect):
    for d in perfect[nn]:
        for s in sds_like[nn]:
            if any((s[x][0] - d[x][0]) % 2 or (s[x][1] - d[x][1]) % 2 for x in range(p)):
                continue
            a = {}
            for x in range(p):
                a[(x, 0)] = ((s[x][0] + d[x][0]) // 2, (s[x][1] + d[x][1]) // 2)
                a[(x, 1)] = ((s[x][0] - d[x][0]) // 2, (s[x][1] - d[x][1]) // 2)
            corr = {}
            for (dx, dy) in a:
                tot = (0, 0)
                for (x, y) in a:
                    tot = add(tot, mul(a[((x + dx) % p, (y + dy) % 2)], conj(a[(x, y)])))
                corr[(dx, dy)] = tot
            mu = corr[(1, 0)]
            assert all(corr[k] == mu for k in corr if k != (0, 0)) and mu[1] == 0 and corr[(0, 0)] == (nn + mu[0], 0)
            objects += 1
            z = [add(a[(j, 0)], a[(j, 1)]) for j in range(p)]
            for i in range(p):
                for j in range(p):
                    for g in range(2):
                        c = (0, 0)
                        for y in range(2):
                            c = add(c, mul(a[(i, (y + g) % 2)], conj(a[(j, y)])))
                        wz = mul(z[i], z[j] if broken else conj(z[j]))
                        if (2 * c[0] - wz[0]) % p or (2 * c[1] - wz[1]) % p:
                            viol += 1
            def nrm(u):
                return u[0] * u[0] - u[0] * u[1] + u[1] * u[1]
            emax = max(nrm(a[(j, 0)]) + nrm(a[(j, 1)]) for j in range(p))
            efail += 0 if 2 * emax >= p else 1
print(f"Z[w], p={p}, R={R}, broken={broken}: perfect n {sorted(perfect)}; objects {objects}; S_h violations {viol}; rule E failures {efail}")
