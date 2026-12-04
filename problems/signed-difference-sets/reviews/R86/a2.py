"""Angle 2, independent: Tan's group of T = 1 mod p on the quotient Z_p x Z_r (m = p r), with and
without statement E's exemption, and rule T's weight equation alone (no channel search).
Old: every prime q | n has T in <q> mod m_(q'). New (E): q may instead satisfy q^j = -1 mod m_(q')."""
import math, itertools, collections, sys
from common import load, factor, cyc

def qfree(m, q):
    while m % q == 0:
        m //= q
    return m

def selfconj(q, mq):
    return mq <= 2 or (mq - 1) in cyc(q, mq)

def tan_group(p, r, n, exempt):
    m = p * r
    K = [T for T in range(1, m) if math.gcd(T, m) == 1 and T % p == 1]
    for q in factor(n):
        mq = qfree(m, q)
        if exempt and selfconj(q, mq):
            continue
        H = cyc(q, mq) if mq > 1 else None
        if H is not None:
            K = [T for T in K if T % mq in H]
    return sorted({T % r for T in K})

def weights(p, B):
    out = set()
    for y in itertools.product(range(-B, B + 1), repeat=p - 1):
        y = (0,) + y
        if max(y) - min(y) <= B:
            out.add(p * sum(a * a for a in y) - sum(y) ** 2)
    return sorted(out)

def feasible(sizes, wts, total):
    reach = {0}
    for z in sizes:
        reach = {a + z * w for a in reach for w in wts if a + z * w <= total}
    return total in reach

if __name__ == "__main__":
    ALPHA = 200000
    rows = [r for r in load() if r["fam"] != "X0"]
    res = collections.Counter(); kills = []
    for row in rows:
        v, n = row["v"], row["n"]
        for p in factor(math.gcd(v, n)):
            if p == 2:
                continue
            for r in factor(v):
                if r == p or n % r == 0:
                    continue
                if v % (p * r):
                    continue
                c = v // (p * r)
                old = tan_group(p, r, n, False)
                new = tan_group(p, r, n, True)
                if len(new) <= len(old):
                    continue
                q = p if (selfconj(p, r) and n % (p * p) == 0) else 1
                B = (2 * c) // q
                if (2 * B + 1) ** (p - 1) > ALPHA:
                    res["alphabet"] += 1; continue
                if n % (q * q):
                    continue
                total = (p - 1) * (n // (q * q))
                W = weights(p, B)
                ko = not feasible([1] + [len(old)] * ((r - 1) // len(old)), W, total)
                kn = not feasible([1] + [len(new)] * ((r - 1) // len(new)), W, total)
                res[(ko, kn)] += 1
                if kn:
                    kills.append((row["id"], row["fam"], v, row["k"], row["lam"], n, row["inv"], p, r, c, q, B, len(old), len(new), ko))
    print(dict(res))
    for k_ in kills:
        print(*k_)
