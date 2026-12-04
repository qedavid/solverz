"""C56 o D independently: n = p*m'^2 (p odd prime, p ∤ m'), p | v, odd prime e | v, e != p, gcd(m', pe) = 1, every
prime of m' self-conjugate mod p*e (C5 on the quotient Z_pe makes T = (F-b)/m' integral with autocorrelation p delta + mu)."""
import math
from collections import Counter
from ucom import *

cnt = Counter(); hits = []
for r in table():
    v, k, lam = r["v"], r["k"], r["lam"]
    n = k - lam
    if n <= 2:
        continue
    fn = factor(n)
    odd = [q for q, a in fn.items() if a % 2]
    if len(odd) != 1 or odd[0] == 2 or fn[odd[0]] != 1 or v % odd[0]:
        continue
    p = odd[0]; mp = math.isqrt(n // p)
    assert mp * mp * p == n
    for e in factor(v):
        if e in (2, p) or math.gcd(mp, p * e) != 1:
            continue
        if all(selfconj(q, p * e) and (p * e) % q for q in factor(mp)):
            cnt[(r["status"], mp > 1)] += 1
            if r["status"] != "none":
                hits.append((r["id"], r["status"], r["key"], p, e, mp))
            break
print(dict(cnt)); print(*hits, sep="\n")
