# F1 tables on non-cyclic groups without an SDS: random M-invariant D : G -> {0, +-1} (one random sign per M-orbit on G); on
# every subgroup K over each start (|G/K| <= 120) the true (Y(h), w(h)) must be in the table of its class, Y and w constant on
# classes, and the weight knapsack must reach |supp D|. Checks my ref.Level and the ideator's link2.Level.
# Run from the problem folder.
import sys, random, collections, math
sys.path.insert(0, "scratch/refuter/l1b-angles"); sys.path.insert(0, "scratch/ideator/l1b")
import ref_mut as ref, objctl, link2
random.seed(7)
rows = [([3, 21], 37), ([3, 99], 31), ([9, 27], 37), ([3, 3, 27], 37), ([3, 3, 3, 9], 31), ([7, 49], 37), ([5, 95], 121),
        ([3, 9, 9], 37), ([3, 117], 31), ([3, 135], 31), ([9, 45], 31), ([5, 75], 31), ([3, 3, 45], 31), ([6, 12], 49),
        ([2, 208], 103), ([5, 80], 121), ([14, 28], 25), ([3, 72], 169)]
cnt = collections.Counter()
for grp, n in rows:
    G = ref.Group(grp); M = ref.mult_group(n, G.e)
    if len(M) == 1: cnt["M trivial"] += 1; continue
    orbs = []; seen = set()
    for x in G.elts:
        if x in seen: continue
        o = {G.smul(u, x) for u in M}; seen |= o; orbs.append(o)
    Ks = set()
    for K0 in objctl.starts(G, M):
        for K in ref.subgroups_over(G, K0):
            if 1 < G.v // len(K) <= 120: Ks.add(K)
    for trial in range(3):
        D = {}
        for o in orbs:
            e = random.choice((0, 1, -1, 1, -1))
            if e:
                for x in o: D[x] = e
        kk = len(D)
        for K in Ks:
            for name, L in (("ref", ref.Level(G, K, M)), ("link2", link2.Level(G.elts, list(grp), set(K), M, False))):
                Y = [0] * L.nH; W = [0] * L.nH
                for x, e in D.items(): Y[L.lab[x]] += e; W[L.lab[x]] += 1
                ok = True
                for j, orb in enumerate(L.classes):
                    if len({Y[h] for h in orb}) > 1 or len({W[h] for h in orb}) > 1: ok = False
                    tab = L.vals[j]
                    if Y[orb[0]] not in tab or W[orb[0]] not in tab[Y[orb[0]]]: ok = False
                wk = ref.weight_ok(L, Y, kk) if name == "ref" else link2.weights_ok(L, Y, kk)
                cnt[(name, "ok" if ok and wk else "FAIL")] += 1
                if not (ok and wk): print("FAIL", name, grp, n, G.v // len(K), flush=True)
    print(grp, n, len(M), len(Ks), dict(cnt), flush=True)
print(dict(cnt))
