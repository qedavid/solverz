# Exhaustiveness of the ideator's engines: link2.solve and link4.solve from K versus the naive enumeration of bf.py
# (images on G/K with F1 values and weights). Run from the problem folder.
import sys, os, collections
sys.path.insert(0, "scratch/refuter/l1b-angles"); sys.path.insert(0, "scratch/ideator/l1b")
import ref, bf, link2, link4
from scope import mgroup
tot = collections.Counter()
for grp, v, k, lam in bf.cases:
    G, M, n, s = ref.row_setup(grp, v, k, lam)
    if len(M) == 1: continue
    assert sorted(mgroup(n, G.e)) == sorted(M), (grp, v, k, lam)
    for K in ref.subgroups_over(G, frozenset([G.zero])):
        if not (1 < v // len(K) <= 16): continue
        L = ref.Level(G, K, M)
        if (2 * L.c + 1) ** len(L.classes) > 3_000_000: continue
        allsubs = ref.subgroups_over(G, K)
        plain, filt = bf.naive(G, M, K, n, lam, s, k, allsubs)
        a, _, _ = link2.solve(list(grp), M, set(K), k, lam, n, s, 10**8, solcap=10**7)
        b, _, _ = link4.solve(list(grp), M, set(K), k, lam, n, s, 10**8, solcap=10**7)
        tot["compared"] += 1; tot["images"] += len(filt)
        if sorted(a) != sorted(filt): tot["LINK2 DIFF"] += 1; print("LINK2", grp, v, k, lam, v // len(K), len(a), len(filt))
        if sorted(b) != sorted(filt): tot["LINK4 DIFF"] += 1; print("LINK4", grp, v, k, lam, v // len(K), len(b), len(filt))
print(dict(tot))
