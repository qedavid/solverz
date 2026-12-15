"""Test (S_h) and rule (E) on Z[i]-valued a: Z_p x Z_2 -> Z[i] with flat spectrum, p || n (p = 5 splits in Z[i]).

a = (a0, a1) over Z_p; s = a0 + a1 must have |s^(k)|^2 = n for k != 0, d = a0 - a1 must be perfect (|d^(k)|^2 = n, all k).
We enumerate s, d with entries a+bi, |a|,|b| <= R, pair them (s = d mod 2), and check every object exactly.
"""
import itertools, sys
from collections import defaultdict
import numpy as np

p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
R = int(sys.argv[2]) if len(sys.argv) > 2 else 2
vals = np.array([a + 1j * b for a in range(-R, R + 1) for b in range(-R, R + 1)])
B = len(vals)
zeta = np.exp(2j * np.pi * np.arange(p)[:, None] * np.arange(p)[None, :] / p)  # zeta^(k x)

sds_like = defaultdict(list)  # n -> list of s (flat on k != 0)
perfect = defaultdict(list)   # n -> list of d (flat on all k)
idx_tail = np.array(list(itertools.product(range(B), repeat=p - 1)), dtype=np.int32)
for first in range(B):
    seqs = np.concatenate([np.full((len(idx_tail), 1), first, dtype=np.int32), idx_tail], axis=1)
    x = vals[seqs]                      # (N, p)
    spec = x @ zeta.T                   # spec[:, k] = sum_x x * zeta^(k x)
    mag = np.abs(spec) ** 2
    n = np.rint(mag[:, 1])
    flat = np.all(np.abs(mag[:, 1:] - n[:, None]) < 1e-6, axis=1) & (n > 0)
    good = flat & (n % p == 0) & (n % (p * p) != 0)
    for r in np.nonzero(good)[0]:
        s = tuple(int(t) for t in seqs[r])
        nn = int(n[r])
        sds_like[nn].append(s)
        if abs(mag[r, 0] - nn) < 1e-6:
            perfect[nn].append(s)

def gi(c):
    return (int(round(c.real)), int(round(c.imag)))

def mul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

def conj(u):
    return (u[0], -u[1])

objects = 0
violations = 0
energy_fail = 0
for nn in sorted(perfect):
    for d in perfect[nn]:
        dv = [gi(vals[t]) for t in d]
        for s in sds_like[nn]:
            sv = [gi(vals[t]) for t in s]
            if any((sv[x][0] - dv[x][0]) % 2 or (sv[x][1] - dv[x][1]) % 2 for x in range(p)):
                continue
            a = {}
            for x in range(p):
                a[(x, 0)] = ((sv[x][0] + dv[x][0]) // 2, (sv[x][1] + dv[x][1]) // 2)
                a[(x, 1)] = ((sv[x][0] - dv[x][0]) // 2, (sv[x][1] - dv[x][1]) // 2)
            # exact autocorrelation on Z_p x Z_2
            pts = list(a)
            corr = {}
            for (dx, dy) in pts:
                tot = (0, 0)
                for (x, y) in pts:
                    t = mul(a[((x + dx) % p, (y + dy) % 2)], conj(a[(x, y)]))
                    tot = (tot[0] + t[0], tot[1] + t[1])
                corr[(dx, dy)] = tot
            mu = corr[(1, 0)]
            assert all(corr[k] == mu for k in corr if k != (0, 0)), "not two-level"
            assert corr[(0, 0)][0] - mu[0] == nn and mu[1] == 0
            objects += 1
            z = [(a[(j, 0)][0] + a[(j, 1)][0], a[(j, 0)][1] + a[(j, 1)][1]) for j in range(p)]
            for i in range(p):
                for j in range(p):
                    for g in range(2):
                        c = (0, 0)
                        for y in range(2):
                            t = mul(a[(i, (y + g) % 2)], conj(a[(j, y)]))
                            c = (c[0] + t[0], c[1] + t[1])
                        w = mul(z[i], z[j])  # BROKEN control: no conjugate
                        diff = (2 * c[0] - w[0], 2 * c[1] - w[1])
                        if diff[0] % p or diff[1] % p:
                            violations += 1
            emax = max(sum(a[(j, y)][0] ** 2 + a[(j, y)][1] ** 2 for y in range(2)) for j in range(p))
            if not 2 * emax >= p:
                energy_fail += 1
print(f"p={p} R={R}: n values (SDS-like) {sorted(sds_like)[:12]}..., perfect n {sorted(perfect)}")
print(f"objects a on Z_{p} x Z_2 with {p} || n: {objects}; S_h violations: {violations}; rule E failures: {energy_fail}")
