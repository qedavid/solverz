"""R144: N29069, SDS(325, 324, 99), by a route independent of AJMP.

With the zero at 0 and n = 225 = 1 (mod 4), the mod-4 count (Thm A.2) makes D = D^(-1). Then every chi(D) is real with
chi(D)^2 = n = 15^2, so chi(D) = +-15 is rational, hence D^(t) = D for every t prime to v: D is constant on the
generator sets of cyclic subgroups ("rational classes"). This script lists the classes of a group Z_m1 x ... and tests
every sign pattern on the nonzero classes for the SDS condition, exactly (integer arithmetic).
Controls (n a square, so the same reduction applies): (9, 8, -1) and (25, 24, -1), (49, 48, -1) (Paley type, exist in
Z3^2, Z5^2, Z7^2, not in Z9, Z25, Z49), (9, 8, 7) / (25, 24, 23) (n = 1, D = +-(G - [0])).
Also prints the Fourier-inversion test: m = sqrt(n) must divide v.
"""
import itertools
import math
import sys

import numpy as np


def elements(ms):
    return list(itertools.product(*[range(m) for m in ms]))


def rational_classes(ms):
    els = elements(ms)
    idx = {x: i for i, x in enumerate(els)}
    e = math.lcm(*ms)
    units = [t for t in range(1, e) if math.gcd(t, e) == 1]
    seen = set()
    classes = []
    for x in els:
        if x in seen:
            continue
        orb = {tuple((t * a) % m for a, m in zip(x, ms)) for t in units}
        seen |= orb
        classes.append(sorted(idx[y] for y in orb))
    return els, idx, classes


def search(ms, lam):
    els, idx, classes = rational_classes(ms)
    v = len(els)
    zero = idx[tuple(0 for _ in ms)]
    nz = [c for c in classes if c != [zero]]
    q = len(nz)
    # shift table: add[x][g] = index of x + g
    arr = np.array(els)
    mods = np.array(ms)
    add = np.empty((v, v), dtype=np.int64)
    for gi, g in enumerate(els):
        sh = (arr + np.array(g)) % mods
        add[:, gi] = [idx[tuple(r)] for r in sh]
    C = np.zeros((q, v), dtype=np.int64)
    for i, c in enumerate(nz):
        C[i, c] = 1
    # M[i, j, g] = sum_x C_i(x) C_j(x + g)
    M = np.einsum("ix,jxg->ijg", C, C[:, add])
    hits = []
    pats = np.array(list(itertools.product((1, -1), repeat=q)), dtype=np.int64)
    for start in range(0, len(pats), 4096):
        P = pats[start:start + 4096]
        EE = (P[:, :, None] * P[:, None, :]).reshape(len(P), q * q)
        corr = EE @ M.reshape(q * q, v)
        ok = np.all(np.delete(corr, zero, axis=1) == lam, axis=1)
        for r in np.nonzero(ok)[0]:
            hits.append(P[r])
    return v, [len(c) for c in nz], len(pats), hits


def main():
    tests = [([3, 3], -1), ([9], -1), ([3, 3], 7), ([5, 5], -1), ([25], -1), ([5, 5], 23), ([7, 7], -1), ([49], -1),
             ([5, 65], 99), ([325], 99), ([5, 65], 323), ([325], 323)]
    for ms, lam in tests:
        v, sizes, npat, hits = search(ms, lam)
        n = v - 1 - lam
        m = math.isqrt(n)
        print(f"Z{'xZ'.join(map(str, ms))} (v={v}, k={v - 1}, lambda={lam}), n={n}: {len(sizes)} nonzero classes "
              f"of sizes {sorted(sizes)}, {npat} sign patterns, {len(hits)} SDS; m = {m}, m | v: {v % m == 0}",
              flush=True)


if __name__ == "__main__":
    main()
