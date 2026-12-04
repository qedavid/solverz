"""W2Q row engine, independent: n = 2 mod 4; odd quotients H (coordinate, every type) with gcd(h, n) = 1 and the C25
hypothesis for t = 2 (each odd prime q | n: 2 in <q> mod exp H, or q^i = -1 on H with v_q(n) even); tests (a), (b), (c).
Also lists the `exists` rows in scope and whether a stored object carries them."""
import math
from collections import Counter
from ucom import *


def w2q(r):
    v, k, lam, ms = r["v"], r["k"], r["lam"], r["ms"]
    n = k - lam
    if n % 4 != 2:
        return None
    odd_ms = [qfree(m, 2) for m in ms]
    res = []
    for ds, inv in coord_quotients(odd_ms):
        h = math.prod(inv)
        if h < 3 or math.gcd(h, n) != 1:
            continue
        e = inv[-1]
        ok = all(q == 2 or in_cyclic_group(2, q, e) or (selfconj(q, e) and a % 2 == 0) for q, a in factor(abs(n)).items())
        if not ok:
            continue
        c = v // h
        d = (k + (h - 1) // 2) % 2
        w = (h - 1) // 2 + d
        Q = n + lam * c
        why = ""
        if w > Q: why += "a"
        if (Q - w) % 4: why += "b"
        if w > k: why += "c1"
        if c % 2 and v - k < (h + 1) // 2 - d: why += "c2"
        res.append((inv, c, why))
    return res


if __name__ == "__main__":
    scope, kill = Counter(), Counter(); exl = []
    for r in table():
        x = w2q(r)
        if x is None:
            continue
        if x:
            scope[r["status"]] += 1
        if any(y[2] for y in x):
            kill[r["status"]] += 1
            if r["status"] != "none":
                print("KILL", r["id"], r["status"], r["key"], [y for y in x if y[2]])
        if r["status"] == "exists" and x:
            exl.append((r["id"], r["key"], [y[0] for y in x][:4]))
    print("in scope", dict(scope), "killed", dict(kill))
    print("exists rows in scope:"); [print("  ", e) for e in exl]
