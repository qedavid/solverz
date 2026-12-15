"""Mutation control for the W2Q row rule: drop one hypothesis at a time; a sound rule that is sharp should then kill
some `exists` row."""
import math
from collections import Counter
from ucom import *


def kills(r, use_mult=True, use_gcd=True, use_n=True):
    v, k, lam, ms = r["v"], r["k"], r["lam"], r["ms"]
    n = k - lam
    if use_n and n % 4 != 2:
        return False
    if not use_n and n % 2:
        return False
    for ds, inv in coord_quotients([qfree(m, 2) for m in ms]):
        h = math.prod(inv)
        if h < 3 or (use_gcd and math.gcd(h, n) != 1):
            continue
        e = inv[-1]
        if use_mult and not all(q == 2 or in_cyclic_group(2, q, e) or (selfconj(q, e) and a % 2 == 0)
                                for q, a in factor(abs(n)).items() if n):
            continue
        c = v // h; d = (k + (h - 1) // 2) % 2; w = (h - 1) // 2 + d; Q = n + lam * c
        if w > Q or (Q - w) % 4 or w > k or (c % 2 and v - k < (h + 1) // 2 - d):
            return True
    return False


rows = [r for r in table() if r["status"] == "exists"]
for name, kw in [("as stated", {}), ("no multiplier hyp", dict(use_mult=False)), ("no gcd hyp", dict(use_gcd=False)),
                 ("n = 0 mod 4 allowed", dict(use_n=False))]:
    ks = [r["id"] + " " + r["key"] for r in rows if kills(r, **kw)]
    print(name, "exists killed:", len(ks), ks[:5])
