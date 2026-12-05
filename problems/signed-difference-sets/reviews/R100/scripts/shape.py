"""Coset distribution of support for every translate, over the cosets of every subgroup of order 9 and 3 (C3 x C9 / C3^3)."""
import sys, itertools
from sds import load, elems, add, neg
o = sys.argv[1]
mods, D = load(o); G = elems(mods); z = tuple(0 for _ in mods)
def gen_sub(gens):
    S = {z}
    while True:
        new = {add(a, g, mods) for a in S for g in gens} | S
        if new == S: return frozenset(S)
        S = new
subs = set()
for a in G:
    for b in G:
        S = gen_sub([a, b])
        if len(S) in (3, 9): subs.add(S)
res = set()
for S in subs:
    if len(S) != 9: continue
    # cosets of S: support sizes and signed sums per coset
    reps = []; seen = set()
    for g in G:
        if g in seen: continue
        C = {add(g, h, mods) for h in S}; seen |= C; reps.append(C)
    prof = sorted((sum(1 for x in C if x in D), sum(D.get(x, 0) for x in C)) for C in reps)
    res.add((tuple(sorted(S))[:3], tuple(prof)))
for r in sorted(res, key=lambda r: r[1]): print(r[1])
