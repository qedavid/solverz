"""Exact check at one prime by direct correlation (no cyclotomic numbers, no forms):
D = e_Z[0] + sum e_i C_i ; c(d) = sum_x D(x) D(x-d) for d = g^m, m = 0..7 (D is <g^8>-invariant, so these 8 values
are all nonzero shifts). usage: python verify_big.py p pattern [pattern ...] ; tries multipliers k = 1,3,5,7."""
import sys
import numpy as np
from octic import factor, prim_root, parse

p = int(sys.argv[1]); pats = sys.argv[2:]
g = prim_root(p); f = (p - 1) // 8
zeta = pow(g, f, p); roots = {pow(zeta, k, p): k for k in range(8)}
CH = 1 << 22
cls = np.zeros(p, dtype=np.uint8); cls[0] = 8
for a in range(1, p, CH):
    z = np.arange(a, min(a + CH, p), dtype=np.int64)
    r = np.ones_like(z); b = z.copy(); e = f
    while e:
        if e & 1: r = r * b % p
        b = b * b % p; e >>= 1
    c = np.full(len(z), 9, dtype=np.uint8)
    for val, k in roots.items(): c[r == val] = k
    assert np.all(c < 8)
    cls[a:a + len(z)] = c
print("p", p, "g", g, "class sizes", np.bincount(cls, minlength=9)[:9].tolist(), flush=True)
for pat in pats:
    e0 = parse(pat)
    for k in (1, 3, 5, 7):
        e = [0] * 8
        for i in range(8): e[(k * i) % 8] = e0[i]
        lut = np.array(e + [e0[8]], dtype=np.int8)
        D = lut[cls]
        kk = int(np.abs(D.astype(np.int64)).sum()); s = int(D.astype(np.int64).sum())
        vals = []
        for m in range(8):
            d = pow(g, m, p); tot = 0
            # sum_x D[x] D[x-d]: x in [d,p): D[x]D[x-d]; x in [0,d): D[x]D[x-d+p]
            for a in range(0, p, CH):
                bnd = min(a + CH, p)
                xs = np.arange(a, bnd, dtype=np.int64)
                tot += int((D[xs].astype(np.int64) * D[(xs - d) % p]).sum())
            vals.append(tot)
        sds = len(set(vals)) == 1
        print(f"  {pat} k={k}: |supp|={kk} sum={s} c(g^m)={vals} SDS={sds}" + (f" (v,k,lambda)=({p},{kk},{vals[0]}) n={kk - vals[0]}" if sds else ""), flush=True)
