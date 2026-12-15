"""R150: every signed difference set in Z_9 and Z_18 (all f in {0,+-1}^u with f f^(-1) = n + lam Z_u), p = 3.

For each set with n > 0 and each t = 1 (mod p w), t != 1 (mod u) in the decomposition group mod u of every
prime of n (Result 2.2, as Lean's `hdec`), record: the levels y_g (chi_x(f^(t)) = chi_x(y_g) chi_x(f), p not
dividing x, g = gcd(x, w)), whether all y_g agree, whether a translate of f is constant on the cosets of P
outside p Z_u (Leung-Schmidt Thm A with F_u = p), and the bound p(p-1)n <= (u/p)(p^2-1). Split by gcd(n, w).
"""
import itertools
import sys
from math import gcd
import numpy as np
from arith import primes_of, in_dec


def all_sds(u):
    split = min(12, u)
    suf = np.array(list(itertools.product((-1, 0, 1), repeat=split)), dtype=np.int8)
    found = []
    for pre in itertools.product((-1, 0, 1), repeat=u - split):
        D = np.hstack([np.broadcast_to(np.array(pre, dtype=np.int8), (len(suf), u - split)), suf]).astype(np.int16)
        c1 = (D * np.roll(D, -1, axis=1)).sum(1)
        keep = np.ones(len(D), dtype=bool)
        for s in range(2, u // 2 + 1):
            idx = np.nonzero(keep)[0]
            cs = (D[idx] * np.roll(D[idx], -s, axis=1)).sum(1)
            keep[idx[cs != c1[idx]]] = False
            if not keep.any():
                break
        for r in np.nonzero(keep)[0]:
            found.append(D[r].copy())
    return found


def analyse(u, p, w):
    sets = all_sds(u)
    P = [k * (u // p) for k in range(p)]
    e = np.exp(2j * np.pi * np.arange(u) / u)
    tally = {}
    for f in sets:
        k = int((f != 0).sum()); lam = int((f * np.roll(f, -1)).sum()); n = k - lam
        if n <= 0:
            continue
        for t in range(u):
            if gcd(t, u) != 1 or t % (p * w) != 1 % (p * w) or t % u == 1:
                continue
            if not all(in_dec(t, q, u) for q in primes_of(n)):
                continue
            ys = {}
            for x in range(u):
                if x % p == 0:
                    continue
                chi = lambda a: complex((f * e[(a * np.arange(u)) % u]).sum())
                ratio = chi(x * t % u) / chi(x)
                y = [y for y in P if abs(ratio - e[x * y % u]) < 1e-9]
                assert len(y) == 1, (f, t, x, ratio)
                ys.setdefault(gcd(x, w), set()).add(y[0])
            assert all(len(v) == 1 for v in ys.values())
            equal = len(set.union(*ys.values())) == 1
            confined = any(all(len({int(f[(x + g + j * (u // p)) % u]) for j in range(p)}) == 1
                               for x in range(u) if x % p) for g in range(u))
            bound = p * (p - 1) * n <= (u // p) * (p * p - 1)
            key = (gcd(n, w) == 1, n, equal, confined, bound)
            tally[key] = tally.get(key, 0) + 1
    print(f"Z_{u} (p={p}, w={w}): {len(sets)} sets (incl. 0); (gcd(n,w)=1, n, y_g equal, confined, bound): count")
    for key in sorted(tally):
        print("  ", key, tally[key])


if __name__ == "__main__":
    analyse(9, 3, 1)
    analyse(18, 3, 2)
    sys.stdout.flush()
