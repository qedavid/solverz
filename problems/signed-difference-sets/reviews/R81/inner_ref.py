# Independent check of Angle 2 (G1/G2): for each image Y on H = G/K (from ref.images: F1 values and weights on every quotient
# over K), each M-class of cosets gets an orbit-sign vector on its representative coset; D is extended to the whole class by
# D(ux) = D(x) and its correlation sum over the class is computed directly at EVERY g in K \ 0. Knapsack over the classes:
# sum of weights = k, sum of correlations = lam at every g. Usage: inner_ref.py ID grp v k lam kind t
import sys, os, itertools, collections, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref
from killchk import start
MAXR = 13

def class_table(G, M, L, j, K, gl, maxR=None):
    maxR = MAXR if maxR is None else maxR
    orb = L.classes[j]; h = orb[0]
    Mh = [u for u in M if L.act[u][h] == h]
    pts = [x for x in G.elts if L.lab[x] == h]
    left = set(pts); orbs = []
    while left:
        x = min(left); o = sorted({G.smul(u, x) for u in Mh}); left -= set(o); orbs.append(o)
    if len(orbs) > maxR: return None
    # one u per member coset
    trans = {}
    for u in M: trans.setdefault(L.act[u][h], u)
    assert sorted(trans) == orb
    tab = collections.defaultdict(set)
    for eps in itertools.product((0, 1, -1), repeat=len(orbs)):
        D = {}
        for e, o in zip(eps, orbs):
            if e:
                for x in o: D[x] = e
        for u in trans.values():
            for x in list(D.keys()):
                y = G.smul(u, x)
                if y in D: assert D[y] == D[x]
        Dfull = {}
        for u in trans.values():
            for x, e in D.items(): Dfull[G.smul(u, x)] = e
        y = sum(D.values()); w = len(D)
        T = tuple(sum(e * Dfull.get(G.add(x, g), 0) for x, e in Dfull.items()) for g in gl)
        tab[y].add((len(orb) * w, T))
    return tab

def run(grp, v, k, lam, kind, t, cap=3_000_000):
    G, M, n, s = ref.row_setup(grp, v, k, lam)
    K = start(G, kind, t)
    surv, info = ref.images(G, M, K, n, lam, s, k, cap=cap)
    if surv is None: return "capY", info
    L = ref.Level(G, K, M)
    gl = sorted(g for g in K if g != G.zero)
    tabs = []
    for j in range(len(L.classes)):
        tb = class_table(G, M, L, j, K, gl)
        if tb is None: return "capR", info
        tabs.append(tb)
    alive = 0
    for Y in surv:
        st = {(0, tuple(0 for _ in gl))}
        for j, orb in enumerate(L.classes):
            opts = tabs[j].get(Y[orb[0]], ())
            st = {(a + w, tuple(p + q for p, q in zip(A, T))) for a, A in st for w, T in opts if a + w <= k}
            if not st: break
        if (k, tuple(lam for _ in gl)) in st: alive += 1
    return ("kill2" if alive == 0 else "pass"), dict(images=len(surv), alive=alive, K=len(K), H=L.nH, trace=info["trace"])

if __name__ == "__main__":
    rid, grp, v, k, lam, kind, t = sys.argv[1], json.loads(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6], int(sys.argv[7])
    t0 = time.time()
    print(rid, grp, v, k, lam, kind + str(t), run(grp, v, k, lam, kind, t), round(time.time() - t0, 1), flush=True)
