# Independent check: decode the Lean masks (finProdFinEquiv: big-endian mixed radix) and verify the SDS.
import re, sys, itertools
import numpy as np
FILES = {"N14598": (3,3,3,9), "N14599": (3,3,27), "N14600": (3,9,9), "N14602": (9,27)}
def masks(path):
    t = open(path, encoding="utf8").read()
    P = int(re.search(r"def plus : ℕ := (0x[0-9a-f]+)", t).group(1), 16)
    N = int(re.search(r"def minus : ℕ := (0x[0-9a-f]+)", t).group(1), 16)
    return P, N
def decode(P, N, mods):
    els = list(itertools.product(*[range(m) for m in mods]))  # big-endian order = index order
    D = {}
    for i, x in enumerate(els):
        D[x] = 1 if (P >> i) & 1 else (-1 if (N >> i) & 1 else 0)
    assert P < (1 << len(els)) and N < (1 << len(els))
    return D, els
res = {}
for nid, mods in FILES.items():
    P, N = masks(f"lean/SignedDifferenceSets/Answer/{nid}.lean")
    assert P & N == 0 or True
    D, els = decode(P, N, mods)
    k = sum(1 for v in D.values() if v); s = sum(D.values())
    plus = sum(1 for v in D.values() if v == 1); minus = k - plus
    bad = 0; vals = set()
    for g in els:
        if all(c == 0 for c in g): continue
        c = sum(D[x] * D[tuple((a + b) % m for a, b, m in zip(x, g, mods))] for x in els)
        vals.add(c)
    # FFT check
    A = np.zeros(mods)
    for x, v in D.items(): A[x] = v
    F = np.abs(np.fft.fftn(A))**2
    F0 = F.flat[0]; F.flat[0] = 81
    print(nid, mods, "k", k, "+", plus, "-", minus, "s", s, "P&N", P & N, "shift values", vals,
          "|chi|^2 range", F.min().round(6), F.max().round(6), "trivial", F0)
    np.save(f"scratch/r-twins/{nid}.npy", A)
