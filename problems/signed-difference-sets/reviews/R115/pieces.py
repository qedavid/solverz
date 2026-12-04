# Decompose each Lean set over N (index 3; last coordinate split 3d+t) and check the building-set property;
# for N14598 (N = C3^4) check the owned point sets of PG(3,3) are ovoids (10-caps, no 3 collinear).
import numpy as np, itertools
FILES = {"N14598": (3,3,3,9), "N14599": (3,3,27), "N14600": (3,9,9), "N14602": (9,27)}
for nid, mods in FILES.items():
    D = np.load(f"scratch/r-twins/{nid}.npy")
    m = mods[-1]
    pieces = [D[..., t::3] for t in range(3)]  # A_t(x, d) = D(x, 3d + t)
    sums = [int(p.sum()) for p in pieces]
    F = [np.fft.fftn(p) for p in pieces]
    shape = pieces[0].shape
    ok = True; owners = {}
    for idx in itertools.product(*[range(n) for n in shape]):
        if not any(idx): continue
        nz = [t for t in range(3) if abs(F[t][idx]) > 1e-6]
        if len(nz) != 1 or abs(abs(F[nz[0]][idx]) - 9) > 1e-6: ok = False
        owners[idx] = nz[0] if len(nz) == 1 else None
    print(nid, "N shape", shape, "piece sums", sums, "building set (one owner, |psi|=9):", ok,
          "owned counts", [sum(1 for v in owners.values() if v == t) for t in range(3)])
    if nid == "N14598":
        # points of PG(3,3): characters up to scalar
        pts = {}
        for idx, t in owners.items():
            v = np.array(idx) % 3
            # normalise: first nonzero coordinate = 1
            j = next(i for i in range(4) if v[i]); v = (v * (1 if v[j] == 1 else 2)) % 3
            pts.setdefault(tuple(v), set()).add(t)
        assert all(len(s) == 1 for s in pts.values()), "class split between pieces"
        P = {t: [p for p, s in pts.items() if t in s] for t in range(3)}
        def rank(vs):
            M = np.array(vs) % 3; r = 0; M = M.copy()
            for c in range(4):
                piv = next((i for i in range(r, len(M)) if M[i, c] % 3), None)
                if piv is None: continue
                M[[r, piv]] = M[[piv, r]]; M[r] = (M[r] * (1 if M[r, c] == 1 else 2)) % 3
                for i in range(len(M)):
                    if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % 3
                r += 1
            return r
        for t in range(3):
            print("  piece", t, "owns", len(P[t]), "points; collinear triples:",
                  sum(1 for a, b, c in itertools.combinations(P[t], 3) if rank([a, b, c]) == 2))
