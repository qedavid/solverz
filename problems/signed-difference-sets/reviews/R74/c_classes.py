"""C3/C4 premise: 'a class mod 2 fixes centre and type'. For the Y_tau list (sum m, YY^(-1) = m^2, orbit-constant
for x -> px) on Z_q: do distinct (list element up to sign, translate) have distinct reductions mod 2?"""
import itertools
import numpy as np
from join_check import orbits, enum_list
for q, m, p, bound in [(3, 5, 5, 8), (5, 3, 3, 8), (11, 3, 3, 8), (13, 3, 3, 8), (19, 5, 5, 8), (29, 7, 7, 8), (37, 7, 7, 8), (11, 5, 5, 8)]:
    els, orbs = orbits([q], p)
    L = enum_list([q], orbs, q, m, m * m, 0, bound)
    red = {}
    clash = 0
    for i, y in enumerate(L):
        for h in range(q):
            r = tuple(np.roll(y, h) % 2)
            if r in red and red[r] != (i, h): clash += 1
            red.setdefault(r, (i, h))
    print(f"Z{q} m={m}: list {len(L)}, (element, translate) pairs {len(L) * q}, distinct reductions {len(red)}, clashes {clash}")
