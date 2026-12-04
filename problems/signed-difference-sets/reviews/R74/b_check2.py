"""Exact fixed-fibre check (Angle B) on every L = 0 row where the half enumeration is small: meet in the middle
over d in [-c, c]^E split by the last bit of e. Same conditions as b_check.py; f from the orbits of x -> px on V."""
import itertools, math, sys, os
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "ideator", "g2"))
from rows import load  # parameter loader only (id, v, k, lam, m, U, Vf)

def prime_of(m): return {3: 3, 9: 3, 5: 5, 7: 7}[m]

def orbit_gcd(Vf, p):
    els = list(itertools.product(*[range(f) for f in Vf]))
    seen, g = {tuple(0 for _ in Vf)}, 0
    for x in els:
        if x in seen: continue
        y, sz = x, 0
        while y not in seen:
            seen.add(y); y = tuple(a * p % f for a, f in zip(y, Vf)); sz += 1
        g = math.gcd(g, sz)
    return g

def walsh(r):
    E = list(itertools.product((0, 1), repeat=r))
    return np.array([[(-1) ** sum(a * b for a, b in zip(t, e)) for e in E] for t in E], dtype=np.int64)

def two_sc(w):
    return w <= 2 or any(pow(2, j, w) == w - 1 for j in range(1, w))

def exact(rw):
    p = prime_of(rw["m"]); f = orbit_gcd(rw["Vf"], p)
    r = len(rw["U"]); c = rw["oU"] >> r; s = rw["s"]; m = rw["m"]
    if f == 1: return f, None
    hn = 1 << (r - 1)
    if (2 * c + 1) ** hn > 20000: return f, "too big"
    half = np.array(list(itertools.product(range(-c, c + 1), repeat=hn)), dtype=np.int64)
    H = half @ walsh(r - 1).T; sums = half.sum(axis=1)
    B = rw["oU"]
    vals = np.arange(-B, B + 1)
    g1 = ((vals - 2 * m) % f == 0) | ((vals + 2 * m) % f == 0)
    g0 = ((vals - s) % f == 0) | ((vals + s) % f == 0)
    sc = two_sc(rw["expV"]); cnt = 0
    for i in range(len(half)):
        Pp = H[i] + H; Mm = H[i] - H
        ok = g0[Pp[:, 0] + B] & g1[Pp[:, 1:] + B].all(axis=1) & g1[Mm + B].all(axis=1)
        if sc: ok &= (sums[i] + sums) % 2 == 0
        cnt += int(ok.sum())
    return f, cnt

for rw in load():
    L = (rw["v"] - 2 * rw["s"] + rw["lam"]) // rw["m"] ** 2
    if L != 0: continue
    f, cnt = exact(rw)
    print(rw["id"], rw["U"], rw["Vf"], "f", f, "exact solutions:", cnt, flush=True)
