"""(4) the 9 rows and (3) the table controls."""
import math
from h97_rules import *

IDS = "N31865 N31877 N31976 N32009 N32093 N32150 N32168 N32169 N32171".split()
allr = {r[0]: r for r in rows()}
for i in IDS:
    _, v, k, lam, shape, st, raw = allr[i]
    n = k - lam
    s2 = n + lam * v
    s = math.isqrt(s2) if s2 >= 0 else None
    print(i, raw["key"], "status", st, "n", n, factor(n), "s^2", s2, "s", s if s is not None and s * s == s2 else "NOT SQUARE",
          "W2", w2_kill(v, k, lam, shape), "PZ", pz_kill(v, k, lam, shape))
# table-wide
cnt = {}
for i, v, k, lam, shape, st, raw in allr.values():
    hw, _ = w2_hyp(v, k - lam, shape)
    kw, _ = w2_kill(v, k, lam, shape)
    kp, _ = pz_kill(v, k, lam, shape)
    pzp = pz_planar(v, k, lam)
    c = cnt.setdefault(st, [0, 0, 0, 0])
    c[0] += hw; c[1] += kw; c[2] += pzp; c[3] += kp
    if st == "exists" and (hw or pzp):
        print("EXISTS", i, raw["key"], "W2hyp", hw, "W2kill", kw, "PZ planar", pzp, "PZkill", kp)
    if st == "open" and (kw or kp):
        print("OPEN-KILLED", i, raw["key"], "W2" if kw else "PZ")
print("status: [W2 hyp, W2 kill, PZ planar, PZ kill]", cnt)
