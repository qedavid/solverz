"""Cross-check E34's two list engines: xspec (spectral + xeng) and xlists' xenum orbit search, per (key, u)."""
import os, sys, time, json
sys.path.insert(0, os.path.abspath("../../experiments/E34"))
import xlists as XL
import xspec
J = XL.J
sec = float(sys.argv[1]); which = sys.argv[2]
for arg in sys.argv[3:]:
    key, u = arg.rsplit(":", 1); u = int(u)
    row = J.Row(*J.parse_key(key))
    for eng in which.split(","):
        t0 = time.time()
        try:
            if eng == "spec": info, size = xspec.channel_list(row, u, time.time() + sec)
            else: info, size = XL.channel_list(row, u, time.time() + sec)
        except Exception as e: size = f"{type(e).__name__}:{e}"
        print(key, u, eng, size, f"{time.time()-t0:.1f}s", flush=True)
