"""Broken-rule controls: drop one W2 hypothesis at a time; count `exists` rows the broken rule would kill."""
import math
from h97_rules import *

drop = {"none": [], "v2": [], "gcd": [], "M": []}
for i, v, k, lam, shape, st, raw in rows():
    if st != "exists" or v % 2 == 0:
        continue
    n = k - lam
    if n <= 0 or k in ((v - 1) // 2, (v + 1) // 2):
        continue
    v2ok = n % 4 == 2
    gok = math.gcd(v, n) == 1
    ok, why = w2_hyp(v, n, shape)
    e = exp_of(shape)
    mok = gok and all(power_witness(q, 2, e) is not None for q in factor(n))
    if v2ok and gok and mok:
        drop["none"].append(i)
    # broken rule without v2 test (n even only): kills if gcd and M hold and n even
    if n % 2 == 0 and gok and mok and not v2ok:
        drop["v2"].append(f"{i}{raw['key']}")
    if v2ok and not gok:
        drop["gcd"].append(f"{i}{raw['key']}")
    if v2ok and gok and not mok:
        drop["M"].append(f"{i}{raw['key']}")
for kname, lst in drop.items():
    print(kname, len(lst), lst[:8])
