"""Generate SDSs on cyclic Z_v fixed by a multiplier t (orbit sign vectors, exhaustive per (v, t)), keep those with
n = 2 (mod 4), and run the full W2Q chain (fixed translate, parity, (a)-(c)) on every odd quotient in scope, in
particular proper quotients (c > 1), which the stored sets never reach.  Plus Paley-type sets on prime p."""
import math, sys
import numpy as np
from ucom import *
from w2q_full import hyp, check_F

MAXORB = 13


def orbits_mult(v, t):
    seen = [False] * v; orbs = []
    for x in range(v):
        if seen[x]:
            continue
        o, y = [], x
        while not seen[y]:
            seen[y] = True; o.append(y); y = y * t % v
        orbs.append(o)
    return orbs


def search(v, t):
    orbs = orbits_mult(v, t)
    no = len(orbs)
    if no > MAXORB:
        return []
    Ind = np.zeros((no, v), dtype=np.int64)
    for i, o in enumerate(orbs):
        Ind[i, o] = 1
    total = 3 ** no; pw = 3 ** np.arange(no, dtype=np.int64); out = []
    for start in range(0, total, 200000):
        I = np.arange(start, min(total, start + 200000), dtype=np.int64)
        A = (I[:, None] // pw[None, :]) % 3 - 1
        D = A @ Ind
        P = np.abs(np.fft.fft(D, axis=1)) ** 2
        flat = np.all(np.abs(P[:, 1:] - P[:, 1:2]) < 1e-6, axis=1)
        for d, p in zip(D[flat], P[flat, 1]):
            n = int(round(p))
            if n % 4 == 2:
                out.append(d)
    return out


if __name__ == "__main__":
    import time
    stats = {}; bad = 0; seen = set(); T0 = time.time()
    for v in range(14, 120):
        if not any(v % h == 0 and v > h for h in (7, 23, 31, 47)):
            continue
        parts = set(); ts = []
        for t in range(2, v):
            if math.gcd(t, v) != 1:
                continue
            sig = tuple(sorted(tuple(sorted(o)) for o in orbits_mult(v, t)))
            if sig in parts or len(sig) > MAXORB:
                continue
            parts.add(sig); ts.append(t)
        for t in ts:
            for d in search(v, t):
                key = tuple(int(x) for x in d)
                if key in seen:
                    continue
                seen.add(key)
                k = int(np.count_nonzero(d))
                lam = int(sum(int(d[x]) * int(d[(x + 1) % v]) for x in range(v))); n = k - lam
                D = {(x,): int(d[x]) for x in range(v) if d[x]}
                for ds, inv in coord_quotients([qfree(v, 2)]):
                    h = math.prod(inv)
                    if h < 3 or not hyp(h, inv[-1], n):
                        continue
                    r = check_F(contract(D, ds), ds, k, v, lam)
                    kk = (v, k, lam, h, v // h)
                    stats[kk] = stats.get(kk, 0) + 1
                    if r != (True, True, True):
                        bad += 1; print("FAIL", kk, r, key)
        print("v", v, "subgroups", len(ts), "elapsed %.0f s" % (time.time() - T0), flush=True)
    print("SDS-quotient pairs tested (v, k, lam, h, c): count")
    for kk in sorted(stats):
        print("  ", kk, stats[kk])
    print("failures", bad, "proper quotients (c>1):", sum(c for kk, c in stats.items() if kk[4] > 1))
