"""Positive control for Angle D (exploration): E = {+-(x^i mod g)}, g the ternary Golay generator, in F_3^5 (the
Berlekamp-van Lint-Seidel coset graph). D = G - [0] - 2E must be an SDS (243, 242, 161) on Z_3^5; check D1 (E = -E,
E^2 = 20 + 2G - E) and D2 (E^(2) = E)."""
import itertools
import numpy as np
for g in ([-1, 0, 1, -1, 1, 1], [-1, 1, -1, 1, 0, 1]):  # coefficients x^0..x^5 (two reciprocal QR-code generators)
    cols = []
    r = [1, 0, 0, 0, 0]
    for i in range(11):
        cols.append(tuple(c % 3 for c in r))
        # multiply by x mod g
        top = r[4]; r = [0] + r[:4]
        r = [(r[t] - top * g[t]) % 3 for t in range(5)]
    E = set(cols) | {tuple((-c) % 3 for c in x) for x in cols}
    D = np.ones((3,) * 5, dtype=np.int64); D[(0,) * 5] = 0
    for x in E: D[x] = -1
    F = np.fft.fftn(D); A = np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(int).ravel()
    pts = list(itertools.product(range(3), repeat=5))
    cnt = {p: 0 for p in pts}
    for a in E:
        for b in E: cnt[tuple((x - y) % 3 for x, y in zip(a, b))] += 1
    lam_ok = all(cnt[p] == (1 if p in E else 2) for p in pts if any(p))
    dbl = {tuple(2 * c % 3 for c in x) for x in E} == E
    print('g', g, '|E|', len(E), 'SDS', A[0], set(A[1:]), 'sum', D.sum(), 'E=-E', E == {tuple((-c) % 3 for c in x) for x in E},
          'PDS(1,2)', lam_ok, 'E^(2)=E', dbl)
