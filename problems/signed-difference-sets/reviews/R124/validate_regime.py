"""Validation in the regime of the kills: j = 1, c < p^b, nprime > 1.  Engine vs brute force over Y (s > 0)."""
import lowprio, sys, math, time
import numpy as np
import engine as eng
from validate_brute import brute_exists

shapes = [(2, (3,)), (2, (5,)), (2, (9,)), (2, (3, 3)), (2, (11,)), (3, (2,)), (3, (4,)), (3, (2, 2)), (3, (5,)),
          (3, (7,)), (5, (2,)), (5, (3,)), (7, (2,)), (5, (4,)), (3, (8 // 4 * 5,))]
tally = {}
t0 = time.time()
for p, ks in shapes:
    Kn = int(np.prod(ks))
    for b in (1, 2):
        for c in range(1, min(p ** b, 6)):
            v = p * Kn * c
            for k in range(1, v + 1):
                for lam in range(-k, k + 1):
                    n = k - lam
                    if n <= 0 or n % p ** (2 * b) or n // p ** (2 * b) < 2:
                        continue
                    s2 = k + lam * (v - 1)
                    if s2 < 0 or math.isqrt(s2) ** 2 != s2:
                        continue
                    P = eng.setup(v, k, lam, p, 1, ks, b)
                    try:
                        ex = brute_exists(P, cap=20_000_000)
                    except RuntimeError:
                        tally["skip-brute"] = tally.get("skip-brute", 0) + 1
                        continue
                    info = eng.decide(v, k, lam, p, 1, ks, b, root_cap=20_000_000)[0]
                    key = (ex, info["verdict"])
                    tally[key] = tally.get(key, 0) + 1
                    print(p, ks, (v, k, lam), "b", b, "c", c, "nprime", P["np_"], "brute", ex, info["verdict"],
                          "esols", info["esols"], "roots", info.get("roots"), "boxok", info.get("boxok"), flush=True)
                    if (info["verdict"] == "FOUND") != ex or info.get("c3fail") or info.get("e1_exact_fail"):
                        print("PROBLEM", info, flush=True)
print(tally, "time", round(time.time() - t0), flush=True)
