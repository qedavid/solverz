"""Symmetry closure of E34's exact channel lists: a complete list of the definition is closed under X -> -X,
zeta_u X, the Galois maps sigma_k (k prime to u), V-translates and V-automorphisms h -> s h (s prime to exp V).
A list missing scattered entries fails this. Engine: xspec (spectral, exact) or xenum, as E34 used."""
import os, sys, time, math, json, inspect
import numpy as np
sys.path.insert(0, os.path.abspath("../../experiments/E34"))
import xlists as XL
import xspec
J = XL.J
src = inspect.getsource(XL.channel_list).replace("def channel_list(", "def channel_list_full(") \
    .replace("return info, int(len(allX))", "return info, allX").replace("return info, 0", "return info, np.zeros((0, nV, d), dtype=np.int64)")
exec(src, XL.__dict__)
sec = float(sys.argv[1]); eng = sys.argv[2]
for arg in sys.argv[3:]:
    key, u = arg.rsplit(":", 1); u = int(u)
    row = J.Row(*J.parse_key(key)); d = J.phi(u); RM = J.redmat(u); nV = row.nV
    t0 = time.time()
    try:
        if eng == "spec":
            cl = next(c for c in row.classes() if c["u"] == u)
            ok, L, info = xspec.S.channel_list_spec(row, cl, time.time() + sec, dict(J.CAPS))
            if not ok: raise XL.Cut(info.get("cut"))
        else: L = XL.channel_list_full(row, u, time.time() + sec)[1]
    except Exception as e:
        print(key, u, eng, "CUT", repr(e)[:60], flush=True); continue
    L = np.asarray(L, dtype=np.int64)
    keys = {x.tobytes() for x in L}
    raw = np.zeros((len(L), nV, u), dtype=np.int64); raw[:, :, :d] = L
    maps = []
    maps.append(("neg", lambda R: -R))
    maps.append(("zeta", lambda R: np.roll(R, 1, axis=2)))
    for k in range(2, u):
        if math.gcd(k, u) == 1:
            perm = np.zeros(u, dtype=np.int64)
            for j in range(u): perm[(j * k) % u] = j
            maps.append((f"gal{k}", lambda R, perm=perm: R[:, :, perm]))
    for s in range(2, row.expV):
        if math.gcd(s, row.expV) == 1:
            mv = np.array(row.mulV(s)); maps.append((f"V*{s}", lambda R, mv=mv: R[:, mv, :]))
    maps.append(("V+1", lambda R: R[:, row.addV[1], :]))
    bad = {}
    for name, f in maps:
        Y = np.einsum("nhu,ud->nhd", f(raw), RM)
        miss = sum(1 for y in Y if np.ascontiguousarray(y).tobytes() not in keys)
        if miss: bad[name] = miss
    print(key, u, eng, "size", len(L), "maps", len(maps), "CLOSED" if not bad else f"NOT CLOSED {bad}", f"{time.time()-t0:.1f}s", flush=True)
