"""R143: rows of instances.csv with a prime p || n, p | v (the setting of Section 5.2), by status; and the rows
that Theorem 6.7 covers (n = p odd, a quotient Z_pe) against Corollary 5.7 and the bound p < 2n/p quoted from 4ndrxxs."""
import csv
import re
import sys
from collections import Counter

from sweep import primes_of

rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
st = Counter()
ex = []
inert = Counter()
for r in rows:
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"])
    v, k, lam = int(m[1]), int(m[2]), int(m[3])
    ms = [int(x) for x in m[4].split(",")]
    n = k - lam
    if n <= 0:
        continue
    ps = [p for p in primes_of(n) if n % (p * p) and v % p == 0]
    if ps:
        w = v // ps[0]
        st[(r["status"], "v = p" if w == 1 else "v > p")] += 1
        if r["status"] not in ("none",) and w > 1:
            ex.append((r["id"], r["key"], r["status"], ps))
    if n in primes_of(n) and n % 2 and v % n == 0 and v > n:
        p = n
        odd_e = [e for e in primes_of(v // p) if e % 2 and e != p]
        covered67 = bool(odd_e)          # a quotient Z_pe exists (p || v, e | v/p)
        w = v // p
        inert[(r["status"], "Thm 6.7 applies" if covered67 else "Thm 6.7 does not apply",
               "Cor 5.7 applies" if 3 <= w <= p - 2 else "Cor 5.7 does not")] += 1
print("rows with a prime p || n, p | v, by (status, v = p or not):")
for key, c in sorted(st.items()):
    print("  ", key, c)
print("rows of these with v > p that are not 'none':", len(ex))
for e in ex[:30]:
    print("  ", e)
print("rows with n = p an odd prime, p | v, v > p (all are excluded by p < 2n/p of 4ndrxxs):")
for key, c in sorted(inert.items()):
    print("  ", key, c)

# rows whose evidence names the inertia descent: is n = p, and does Corollary 5.7 apply as well?
c = Counter()
for r in rows:
    if "inertia" not in r["evidence"]:
        continue
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),", r["key"])
    v, k, lam = int(m[1]), int(m[2]), int(m[3])
    n = k - lam
    if primes_of(n) == [n] and v % n == 0:
        c[("n = p", "Cor 5.7 applies too" if 3 <= v // n <= n - 2 else "Cor 5.7 does not apply")] += 1
    else:
        c[("n not prime (used after a division)", r["id"])] += 1
print("rows whose evidence names the inertia descent:")
for key, cnt in sorted(c.items()):
    print("  ", key, cnt)

# parameters only: n = p, v = p w, w with an odd prime factor other than p, and w not in [3, p - 2] (v <= 2000)
import math
out = []
for p in [q for q in range(3, 400) if primes_of(q) == [q]]:
    for w in range(2, 2000 // p + 1):
        if w % p == 0 or not [e for e in primes_of(w) if e % 2]:
            continue
        v = p * w
        for lam in range(1, v):
            k = p + lam
            if k > v:
                break
            s2 = p + lam * v
            s = math.isqrt(s2)
            if s * s == s2 and s <= k and (k - s) % 2 == 0 and not 3 <= w <= p - 2:
                out.append((v, k, lam, p, w))
print("parameter sets with n = p, v = p w <= 2000, an odd prime e | w, outside Corollary 5.7:", len(out),
      "; all have w = p - 1:", all(w == p - 1 for *_, p, w in out), out[:6])
