"""Brute force: every SDS (any k, lam) on small even-order abelian groups; report any with lam odd."""
import itertools
GROUPS = [[2], [4], [2, 2], [6], [8], [2, 4], [2, 2, 2], [10], [12], [2, 6]]
for ms in GROUPS:
    els = list(itertools.product(*[range(m) for m in ms]))
    v = len(els); idx = {e: i for i, e in enumerate(els)}
    add = [[idx[tuple((a + b) % m for a, b, m in zip(x, y, ms))] for y in els] for x in els]
    lams = set()
    for D in itertools.product((-1, 0, 1), repeat=v):
        if D[0] != 1:  # translate so a marked element sits at 0 (skip D = 0); also fixes the sign
            continue
        c = [sum(D[g] * D[add[g][y]] for g in range(v)) for y in range(1, v)]
        if all(x == c[0] for x in c):
            lams.add((sum(1 for x in D if x), c[0]))
    print(ms, "SDS (k, lam):", sorted(lams), "odd lam:", [p for p in lams if p[1] % 2])
