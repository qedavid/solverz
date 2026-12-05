# Validation of ref.images: on small quotients, compare with a naive product enumeration over the M-classes
# (box values, sum s, squares Q, all correlations), filtered by F1 values and weights on every quotient over K.
import sys, os, itertools, math, collections, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref

def naive(G, M, K, n, lam, s, k, allsubs):
    L = ref.Level(G, K, M); c = L.c; Q = n + lam * c
    ncl = len(L.classes); sizes = [len(o) for o in L.classes]
    out = []
    box = range(-c, c + 1)
    for vals in itertools.product(box, repeat=ncl):
        if sum(l * y for l, y in zip(sizes, vals)) != s: continue
        if sum(l * y * y for l, y in zip(sizes, vals)) != Q: continue
        Y = [0] * L.nH
        for j, o in enumerate(L.classes):
            for h in o: Y[h] = vals[j]
        if all(sum(Y[x] * Y[L.addtab[g][x]] for x in range(L.nH)) == lam * c for g in range(1, L.nH)): out.append(Y)
    plain = list(out)
    levels = [ref.Level(G, B, M) for B in allsubs if B != frozenset(G.elts)]
    filt = []
    for Y in out:
        ok = True
        for L2 in levels:
            Y2 = [0] * L2.nH
            for h in range(L.nH): Y2[L2.lab[L.reps[h]]] += Y[h]
            if not ref.values_ok(L2, Y2) or not ref.weight_ok(L2, Y2, k): ok = False; break
        if ok: filt.append(Y)
    return plain, filt

cases = [([3, 21], 63, 41, 4), ([63], 63, 38, 1), ([3, 21], 63, 38, 1), ([3, 27], 81, 20, 1), ([87], 87, 31, 3),
         ([77], 77, 36, 13), ([3, 3, 9], 81, 41, 10), ([35], 35, 21, 10), ([21], 21, 16, 12), ([3, 3, 3], 27, 13, 6)]
# add parameter sets without a known answer: random (k, lam) with s integer and gcd 1
random.seed(1)
for grp in ([3, 15], [45], [3, 3, 5], [5, 5], [25], [7, 7], [49], [3, 9], [27], [39], [3, 13], [55], [5, 11], [9, 5]):
    v = math.prod(grp); found = 0
    for k in range(3, v):
        for lam in range(-3, k):
            n = k - lam
            if n <= 1 or math.gcd(v, n) != 1: continue
            s2 = n + lam * v
            if s2 <= 0 or math.isqrt(s2) ** 2 != s2: continue
            if lam * (v - 1) != s2 - k: continue
            if random.random() < 0.15 and found < 2: cases.append((grp, v, k, lam)); found += 1
tot = collections.Counter()
for grp, v, k, lam in cases:
    G, M, n, s = ref.row_setup(grp, v, k, lam)
    if len(M) == 1: continue
    for K in ref.subgroups_over(G, frozenset([G.zero])):
        if not (1 < v // len(K) <= 16) or len(K) == v: continue
        L = ref.Level(G, K, M)
        if (2 * L.c + 1) ** len(L.classes) > 3_000_000: tot["skipped big"] += 1; continue
        allsubs = ref.subgroups_over(G, K)
        p1, f1 = naive(G, M, K, n, lam, s, k, allsubs)
        p2, _ = ref.images(G, M, K, n, lam, s, k, cap=10**8, solcap=10**7, allsubs=allsubs, plain=True)
        f2, _ = ref.images(G, M, K, n, lam, s, k, cap=10**8, solcap=10**7, allsubs=allsubs)
        okp = sorted(p1) == sorted(p2); okf = sorted(f1) == sorted(f2)
        tot["compared"] += 1; tot["plain images"] += len(p1); tot["filtered images"] += len(f1)
        if not (okp and okf): tot["MISMATCH"] += 1; print("MISMATCH", grp, v, k, lam, v // len(K), len(p1), len(p2), len(f1), len(f2))
print(dict(tot), len(cases))
