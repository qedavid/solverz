"""Control for qkill2 on small groups: (a) h = 1: qkill2's X's up to translation == {G - D : D an SDS with sum +s}
from the brute force; (b) h = 2: the image of every brute-force SDS on each index-2 coordinate quotient is among
qkill2's X's (superset is allowed)."""
import itertools, math, numpy as np, sct, qkill2
from ctl_brute import brute_count
def all_sds(dims, k, lam):
    v = math.prod(dims); s = math.isqrt(k + lam * (v - 1)); q = (k - s) // 2
    pts = list(itertools.product(*[range(t) for t in dims])); out = []
    for sup in itertools.combinations(range(v), k):
        for minus in itertools.combinations(sup, q):
            D = np.zeros(v, dtype=np.int64); D[list(sup)] = 1; D[list(minus)] = -1
            if sct.is_sds(D, dims, k, lam): out.append(D)
    return out
def canon_set(found, e):
    w = math.prod(e); P = sct.points(e); T = np.array([sct.index_of(P + P[t][None, :], e) for t in range(len(P))]); cs = set()
    for vals, pos in found:
        Z = np.zeros(w, dtype=np.int64)
        for a, p in zip(vals, pos): Z[p] = a
        cs.add(sct.canon(Z, T))
    return cs, T
cases = [([2, 4], 4, 0), ([2, 4], 6, 2), ([8], 4, 0), ([2, 2, 2], 6, 2), ([3, 3], 8, -1), ([9], 4, 0), ([3, 3], 4, 0),
         ([4, 4], 6, 2), ([2, 8], 6, 2), ([2, 2, 4], 6, 2), ([16], 4, 0), ([4, 4], 4, 0), ([2, 6], 9, 0), ([3, 3], 7, 1), ([2, 2, 2], 4, 0)]
for dims, k, lam in cases:
    v = math.prod(dims); s = math.isqrt(k + lam * (v - 1))
    if s * s != k + lam * (v - 1) or math.comb(v, k) * math.comb(k, (k - s) // 2) > 3_000_000: continue
    S = all_sds(dims, k, lam)
    found, nodes, info = qkill2.run(dims, v, k, lam); cs, T = canon_set(found, dims)
    bs = {sct.canon(1 - D, T) for D in S}
    print(dims, k, lam, 'SDS', len(S), 'classes', len(bs), 'qkill2 h=1 classes', len(cs), 'EQUAL' if cs == bs else 'DIFF', flush=True)
    for j in range(len(dims)):
        if dims[j] % 2: continue
        e = list(dims); e[j] //= 2
        found2, _, _ = qkill2.run(e, v, k, lam); cs2, T2 = canon_set(found2, e)
        P = sct.points(dims); miss = 0
        for D in S:
            Y = np.zeros(math.prod(e), dtype=np.int64); np.add.at(Y, sct.index_of(P, e), D)
            miss += sct.canon(2 - Y, T2) not in cs2
        print('   quotient', e, 'X', len(cs2), 'missing images', miss, flush=True)
