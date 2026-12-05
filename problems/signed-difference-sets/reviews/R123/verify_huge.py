"""Memory-lean version of verify_big.py for p ~ 8e8 (one int8 array of size p): D = C_0 - C_k - C_3k, k in {1, 5};
c(g^m) = sum_x D(x) D(x - g^m) exactly, by contiguous slices."""
import sys, ctypes
import numpy as np
from octic import prim_root
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
p = int(sys.argv[1]); ks = [int(x) for x in sys.argv[2:]] or [1, 5]
g = prim_root(p); f = (p - 1) // 8
zeta = pow(g, f, p); roots = {pow(zeta, k, p): k for k in range(8)}
CH = 1 << 22
cls = np.zeros(p, dtype=np.int8); cls[0] = 8
for a in range(1, p, CH):
    z = np.arange(a, min(a + CH, p), dtype=np.int64)
    r = np.ones_like(z); b = z.copy(); e = f
    while e:
        if e & 1: r = r * b % p
        b = b * b % p; e >>= 1
    c = np.full(len(z), 9, dtype=np.int8)
    for val, k in roots.items(): c[r == val] = k
    assert np.all(c < 8)
    cls[a:a + len(z)] = c
cnt = np.bincount(cls.astype(np.uint8), minlength=9)
print("p", p, "g", g, "class sizes", cnt.tolist(), flush=True)
def corr(lut, d):   # D = lut[cls], evaluated per chunk (only cls is stored)
    L = lut.astype(np.int64); tot = 0
    for a in range(d, p, CH):          # x in [d, p): D[x] D[x-d]
        bnd = min(a + CH, p); tot += int(np.dot(L[cls[a:bnd]], L[cls[a - d:bnd - d]]))
    for a in range(0, d, CH):          # x in [0, d): D[x] D[x-d+p]
        bnd = min(a + CH, d); tot += int(np.dot(L[cls[a:bnd]], L[cls[a - d + p:bnd - d + p]]))
    return tot
for k in ks:
    lut = np.zeros(9, dtype=np.int8); lut[0] = 1; lut[k % 8] = -1; lut[(3 * k) % 8] = -1
    kk = int(sum(cnt[i] for i in range(9) if lut[i]))
    vals = [corr(lut, pow(g, m, p)) for m in range(8)]
    sds = len(set(vals)) == 1
    print(f"  C0 - C{k} - C{3*k % 8} : |supp|={kk} c(g^m)={vals} SDS={sds}" + (f" ({p},{kk},{vals[0]}) n={kk - vals[0]}" if sds else ""), flush=True)
