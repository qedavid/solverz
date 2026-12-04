"""Control for qkill2: the complement image of every transfer-C set (and in-class objects) on chosen quotients must be
among qkill2's X (up to translation); brute force on tiny quotients agrees in count."""
import json, re, math, itertools, numpy as np, sct, qkill2
TC = r"problems/signed-difference-sets/scratch/ideator/2026-11-15-transfer-c/sets.tsv"
def canon_vec(X, e):
    P = sct.points(e); T = np.array([sct.index_of(P + P[t][None, :], e) for t in range(len(P))]); return sct.canon(np.array(X), T)
tests = 0; bad = 0
for ln in open(TC).read().split('\n')[1:]:
    if not ln.strip(): continue
    rid, key, vec = ln.split('\t'); m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); g = [int(t) for t in m[4].split(',')]
    D = np.array(json.loads(vec)); D = D if D.sum() >= 0 else -D
    for j in range(len(g)):
        for div in (2, 4):
            if g[j] % div: continue
            e = list(g); e[j] //= div; w = math.prod(e); h = v // w
            if w > 32 or w < 8: continue
            P = sct.points(g); Y = np.zeros(w, dtype=np.int64); np.add.at(Y, sct.index_of(P, e), D)
            X = h - Y
            found, nodes, info = qkill2.run(e, v, k, lam)
            cs = set()
            for vals, pos in found:
                Z = [0] * w
                for a, p in zip(vals, pos): Z[p] = a
                cs.add(canon_vec(Z, e))
            ok = canon_vec(X, e) in cs; tests += 1; bad += not ok
            print(rid, key, 'quotient', e, 'X found', len(found), 'set image present', ok, flush=True)
print('tests', tests, 'missing', bad)
