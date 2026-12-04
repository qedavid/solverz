"""R140: signed difference sets with k = v - 1 (one zero) in every abelian group of order v <= 18, exhaustively.

With the zero at 0 (Result 2.3), D is a +-1 vector on the v - 1 nonzero elements. For each SDS found, record
lambda, n = v - 1 - lambda, s, and whether D is symmetric (D(-x) = D(x)) or skew (D(-x) = -D(x)).
Tests: n = 1 mod 4 -> symmetric and (s = 0 or n = m^2, m | s) (Prop 3.6, Thm A.2);
       n = 3 mod 4 -> skew, s = 0, lambda = -1 (the case DGS Thm 2.1 / remark (ii) gives, not stated in Sec. 3.3).
Also Example 3.5: no (9, 8, 1) in either group of order 9.
"""
import ctypes
import itertools
import math
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
from sdslib import Group  # noqa: E402

try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass


def groups_of_order(v):
    """Abelian groups of order v as lists of cyclic factors (invariant-factor free: primary decomposition)."""
    def partitions(n, maxp=None):
        if n == 0:
            yield []
            return
        maxp = maxp or n
        for p in range(min(n, maxp), 0, -1):
            for rest in partitions(n - p, p):
                yield [p] + rest
    f, p, fac = v, 2, {}
    while p * p <= f:
        while f % p == 0:
            fac[p] = fac.get(p, 0) + 1
            f //= p
        p += 1
    if f > 1:
        fac[f] = fac.get(f, 0) + 1
    choices = [[[q ** e for e in part] for part in partitions(a)] for q, a in fac.items()]
    for combo in itertools.product(*choices):
        yield [m for part in combo for m in part]


def main():
    out = Counter()
    bad = []
    for v in range(3, 19):
        for mods in groups_of_order(v):
            G = Group(mods)
            nz = np.arange(1, G.v)
            # all sign vectors on nonzero elements; vectorised autocorrelation
            nvec = 2 ** (v - 1)
            signs = ((np.arange(nvec)[:, None] >> np.arange(v - 1)[None, :]) & 1) * 2 - 1
            D = np.zeros((nvec, v), dtype=np.int8)
            D[:, nz] = signs
            ac = np.zeros((nvec, v), dtype=np.int32)
            for g in range(1, v):
                ac[:, g] = (D.astype(np.int32) * D[:, G.add[:, g]]).sum(axis=1)
            ok = np.all(ac[:, 1:] == ac[:, 1:2], axis=1)
            for idx in np.nonzero(ok)[0]:
                d = D[idx].astype(np.int64)
                lam = int(ac[idx, 1])
                n = v - 1 - lam
                s = int(d.sum())
                sym = bool(np.all(d[G.neg] == d))
                skew = bool(np.all(d[G.neg] == -d))
                key = (v, G.name(), lam, n, s, sym, skew)
                out[key] += 1
                if n > 0 and n % 4 == 1:
                    m = math.isqrt(n)
                    if not sym or not (s == 0 or (m * m == n and s % m == 0)):
                        bad.append(("n=1 mod 4", key))
                if n % 4 == 3 and not (skew and s == 0 and lam == -1):
                    bad.append(("n=3 mod 4", key))
                if (v, k_ := v - 1, lam) == (9, 8, 1):
                    bad.append(("Example 3.5 refuted", key))
    for key, cnt in sorted(out.items()):
        v, name, lam, n, s, sym, skew = key
        print(f"v={v:2d} {name:10s} lam={lam:3d} n={n:3d} (n mod 4 = {n % 4}) s={s:3d} symmetric={sym} skew={skew} count={cnt}")
    print("violations:", bad if bad else "none")


if __name__ == "__main__":
    main()
