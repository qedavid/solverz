"""For each stored SDS object: the subgroups N for which D's cross-correlations between
distinct N-cosets are constant on N (the extension-transfer condition)."""
import sys, glob, json, time, os
sys.path.insert(0, os.path.dirname(__file__))
from grp import *
VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 128
SUBMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
out = {}
files = sorted(glob.glob(os.path.join(ROOT, 'objects', 'O*.txt')), key=lambda f: int(re.findall(r'\d+', os.path.basename(f))[0]))
gcache = {}
for f in files:
    oid = os.path.basename(f)[:-4]
    if oid not in os.environ['ONLY'].split(','): continue
    try:
        hdr = open(f, encoding='utf-8').readline()
        ms = [int(x) for x in re.findall(r'C(\d+)', hdr.split()[0])]
        v = int(np.prod(ms))
        if v > VMAX: continue
        G, D, (v, k, l) = load_object(f)
    except Exception as e:
        print(oid, 'load error', e); continue
    ok = is_sds(G, D, k, l)
    key = tuple(ms)
    if key not in gcache:
        gcache[key] = subgroups(G, SUBMAX)
    subs = gcache[key]
    if subs is None:
        print(oid, ms, 'too many subgroups'); out[oid] = dict(ms=ms, vkl=[v, k, l], sds=ok, skipped=True); continue
    M = D[:, None] * D[G.add]   # M[x,g] = D(x) D(x+g)
    hits = []
    for N in subs:
        n = len(N)
        if n == 1 or n == G.v: continue
        lab, reps = coset_labels(G, N); q = len(reps)
        F = np.zeros((q, G.v), dtype=np.int64)
        np.add.at(F, lab, M)
        order = np.argsort(lab, kind='stable')
        Fs = F[:, order].reshape(q, q, n)       # [t, column coset, within]
        cst = (Fs.max(-1) == Fs.min(-1))
        np.fill_diagonal(cst, True)              # same-coset pairs: no condition
        # column coset index is the coset of g; pair (t, t+g): condition for g not in N, i.e. column coset != lab[0]
        cst[:, lab[0]] = True
        if cst.all():
            w = np.zeros(q, dtype=np.int64); np.add.at(w, lab, D)
            hits.append(dict(N=tstr(type_of_sub(G, N)), Q=tstr(type_of_quot(G, N)),
                             Nt={str(p): list(t) for p, t in type_of_sub(G, N).items()},
                             Qt={str(p): list(t) for p, t in type_of_quot(G, N).items()},
                             w=sorted(w.tolist())))
    out[oid] = dict(ms=ms, vkl=[v, k, l], sds=ok, hits=hits)
    print(oid, ms, (v, k, l), 'sds' if ok else 'NOT SDS', len(hits), sorted(set((h['N'], h['Q']) for h in hits))[:6], flush=True)
json.dump(out, open(os.path.join(os.path.dirname(__file__), f'scan_only_{VMAX}.json'), 'w'))
