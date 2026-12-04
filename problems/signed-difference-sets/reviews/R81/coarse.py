# Check: F1 values + weights on G/K imply them on every coarser quotient G/K2 (K <= K2). Count images on G/K that pass the
# test on G/K alone but fail on some coarser quotient (expected 0).
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref, bf
tot = collections.Counter()
for grp, v, k, lam in bf.cases:
    G, M, n, s = ref.row_setup(grp, v, k, lam)
    if len(M) == 1: continue
    for K in ref.subgroups_over(G, frozenset([G.zero])):
        if not (1 < v // len(K) <= 16): continue
        L = ref.Level(G, K, M)
        if (2 * L.c + 1) ** len(L.classes) > 3_000_000: continue
        allsubs = ref.subgroups_over(G, K)
        plain, filt = bf.naive(G, M, K, n, lam, s, k, allsubs)
        own = [Y for Y in plain if ref.values_ok(L, Y) and ref.weight_ok(L, Y, k)]
        tot["H-only"] += len(own); tot["all levels"] += len(filt)
        if len(own) != len(filt): tot["DIFF"] += 1; print("DIFF", grp, v, k, lam, v // len(K), len(own), len(filt))
print(dict(tot))
