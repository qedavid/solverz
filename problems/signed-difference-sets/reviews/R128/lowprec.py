"""Soundness probe of xenum's certified pruning: rerun xlists' xenum-only lists at low fixed-point precision (looser
bounds must give the SAME lists if the error bounds are sound) and with deliberately broken bounds (must lose some)."""
import os, sys, time, json
E34 = os.path.abspath("../../experiments/E34")
sys.path.insert(0, E34)
import xlists as XL
J = XL.J
VARIANTS = [("fp20", 20, os.path.join(E34, "xenum.exe")), ("fp8", 8, os.path.join(E34, "xenum.exe")),
            ("fp3", 3, os.path.join(E34, "xenum.exe")), ("noerr_fp3", 3, os.path.abspath("xenum_noerr.exe")),
            ("rho/4_fp20", 20, os.path.abspath("xenum_rho4.exe"))]
sec = float(sys.argv[1]); keys = sys.argv[2:]
for key in keys:
    inv, k, lam = J.parse_key(key); row = J.Row(inv, k, lam)
    us = sorted({cl["u"] for cl in row.classes()})
    for name, fp, exe in VARIANTS:
        XL.FP, XL.XENUM = fp, exe
        res = {}
        t0 = time.time()
        try: res["contr"] = len(XL.contraction_list(row, time.time() + sec, both_signs=False))
        except Exception as e: res["contr"] = f"{type(e).__name__}:{e}"
        for u in us:
            try: res[u] = XL.channel_list(row, u, time.time() + sec)[1]
            except Exception as e: res[u] = f"{type(e).__name__}:{e}"
        print(key, name, json.dumps(res), f"{time.time()-t0:.1f}s", flush=True)
