"""R150: one SDS in Z_18 with n = 4 (gcd(n, w) = 2) whose levels y_1, y_2 differ (t = 7)."""
import itertools
import numpy as np
from brute import all_sds
u, p, w, t = 18, 3, 2, 7
e = np.exp(2j * np.pi * np.arange(u) / u)
for f in all_sds(u):
    k = int((f != 0).sum()); lam = int((f * np.roll(f, -1)).sum())
    if k - lam != 4:
        continue
    ys = {}
    for x in range(u):
        if x % p:
            chi = lambda a: complex((f * e[(a * np.arange(u)) % u]).sum())
            r = chi(x * t % u) / chi(x)
            ys.setdefault(np.gcd(x, w), set()).update(y for y in (0, 6, 12) if abs(r - e[x * y % u]) < 1e-9)
    if ys[1] != ys[2]:
        print("f =", list(map(int, f)), "k =", k, "lam =", lam, "n = 4; t = 7: y_1 =", ys[1], "y_2 =", ys[2])
        break
