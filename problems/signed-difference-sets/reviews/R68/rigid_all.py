"""Every known set (objects/, transfer-C sets.tsv) in the class, any order: exact SDS check and numerical check that
every nontrivial character value is sqrt(n) * root of unity (|z| = 1 and z^(2 exp G) = 1, tol 1e-6)."""
import math, re, json, numpy as np, sct, plant
from rowlib import in_class
cnt = bad = 0
items = [(nm, plant.inv_factors(fs), v, k, lam, D.reshape(-1), list(fs)) for nm, fs, v, k, lam, D in plant.objects()]
for ln in open(plant.TC).read().split('\n')[1:]:
    if ln.strip():
        rid, key, vec = ln.split('\t'); m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
        g = [int(t) for t in m[4].split(',')]; items.append((rid, g, int(m[1]), int(m[2]), int(m[3]), np.array(json.loads(vec)), g))
for nm, g, v, k, lam, D, fs in items:
    if not in_class(dict(v=v, k=k, l=lam, g=tuple(g))): continue
    shape = fs                       # check in the object's own coordinates (the class test uses the exponent only)
    ok1 = sct.is_sds(D, shape, k, lam); ok2 = plant.rigid_ok(D, shape, math.isqrt(k - lam)); cnt += 1; bad += not (ok1 and ok2)
    if not (ok1 and ok2): print('FAIL', nm, shape, (v, k, lam), ok1, ok2)
print('in-class known sets checked', cnt, 'failures', bad)
