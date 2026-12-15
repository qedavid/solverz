"""Skipped (many-subgroup) objects: only subgroups N of index <= QMAX, found as annihilators of
subgroups S of the dual of order <= QMAX (dual of prod Z_m is prod Z_m, pairing sum x_i y_i / m_i)."""
import sys, json, os, csv, collections
sys.path.insert(0, os.path.dirname(__file__))
from grp import *
QMAX = int(sys.argv[1]); ids = sys.argv[2].split(',')
here = os.path.dirname(__file__)
def small_subgroups(G, nmax):
    triv = np.array([0], dtype=np.int64)
    seen = {triv.tobytes(): triv}; frontier = [triv]
    while frontier:
        nf = []
        for S in frontier:
            inS = np.zeros(G.v, bool); inS[S] = True; done = inS.copy()
            for g in range(G.v):
                if done[g]: continue
                done[G.add[S, g]] = True
                parts = [S]; e = g
                while not inS[e]:
                    parts.append(G.add[S, e]); e = G.add[e, g]
                if len(parts) * len(S) > nmax: continue
                T = np.sort(np.concatenate(parts)); kk = T.tobytes()
                if kk not in seen: seen[kk] = T; nf.append(T)
        frontier = nf
    return list(seen.values())
out = {}
for oid in ids:
    G, D, (v, k, l) = load_object(os.path.join(ROOT, 'objects', oid + '.txt'))
    assert is_sds(G, D, k, l)
    L = np.lcm.reduce(G.ms)
    # pairing matrix: P[x, y] = sum x_i y_i (L / m_i) mod L
    sc = np.array([L // m for m in G.ms])
    Pm = ((G.E * sc) @ G.E.T) % L
    duals = small_subgroups(G, QMAX)
    M = D[:, None] * D[G.add]
    hits = []; seenN = set()
    for S in duals:
        if len(S) == 1: continue
        N = np.nonzero((Pm[:, S] == 0).all(1))[0]
        n = len(N)
        lab, reps = coset_labels(G, N); q = len(reps)
        F = np.zeros((q, G.v), dtype=np.int64); np.add.at(F, lab, M)
        order = np.argsort(lab, kind='stable'); Fs = F[:, order].reshape(q, q, n)
        cst = (Fs.max(-1) == Fs.min(-1)); np.fill_diagonal(cst, True); cst[:, lab[0]] = True
        if cst.all():
            w = np.zeros(q, dtype=np.int64); np.add.at(w, lab, D)
            hits.append(dict(N=tstr(type_of_sub(G, N)), Q=tstr(type_of_quot(G, N)),
                Nt={str(p): list(t) for p, t in type_of_sub(G, N).items()},
                Qt={str(p): list(t) for p, t in type_of_quot(G, N).items()}, w=sorted(w.tolist())))
    out[oid] = dict(ms=G.ms, vkl=[v, k, l], sds=True, hits=hits)
    print(oid, G.ms, (v, k, l), len(duals), len(hits), sorted(set((h['N'], h['Q']) for h in hits)), flush=True)
json.dump(out, open(os.path.join(here, f'scan2_{QMAX}.json'), 'w'))
