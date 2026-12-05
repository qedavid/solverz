# Independent scan of instances.csv for the Angle-2 rule, using only shapes the referee measured empty (zcount.out).
import csv, re, math, collections, sys
ZERO = {(7, 3): [[4, 2], [2, 2, 2]], (31, 3): [[4, 2], [2, 2, 2]], (13, 3): [[2, 2]], (37, 3): [[2, 2]],
        (19, 3): [[4, 4], [4, 2, 2]] + ([[2, 2, 2, 2]] if "z24" in sys.argv else []), (43, 3): [[4, 4], [4, 2, 2]],
        (11, 7): [[4, 2], [2, 2, 2]], (3, 11): [[2, 2], [4]], (5, 11): [[2, 2]]}
def isprime(x): return x > 1 and all(x % p for p in range(2, math.isqrt(x) + 1))
def contains(U, S):
    U = sorted(U, reverse=True); S = sorted(S, reverse=True)
    return len(S) <= len(U) and all(s <= u for s, u in zip(S, U))
fam = {r["id"]: r["family"] for r in csv.DictReader(open("scratch/w19/fam/families.tsv", encoding="utf-8"), delimiter="\t")}
c = collections.Counter(); hits = []
for r in csv.DictReader(open("instances.csv", newline="", encoding="utf-8")):
    mm = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d, ]*)\]\)", r["key"])
    v, k, lam = int(mm.group(1)), int(mm.group(2)), int(mm.group(3))
    grp = [int(x) for x in mm.group(4).split(",")] if mm.group(4).strip() else [v]
    n = k - lam
    if n < 4: continue
    q = math.isqrt(n)
    if q * q != n or not isprime(q) or v % q == 0: continue
    s2 = n + lam * v; s = math.isqrt(s2)
    if s * s != s2: continue
    cap = 4 if q % 4 == 3 else 2
    U = []
    for o in grp:
        t = 1
        while o % (2 * t) == 0 and 2 * t <= cap: t *= 2
        if t > 1: U.append(t)
    u = math.prod(U)
    for rr in (3, 7, 11):
        if v % rr or (q, rr) not in ZERO: continue
        if not any(contains(U, S) for S in ZERO[(q, rr)]): continue
        eps = [e for e in (1, -1) if (s - e * q) % u == 0]
        if not eps: c[("no rigid image on U", r["status"])] += 1; break
        if all((s - e * q) % rr for e in eps):
            c[("hit", r["status"])] += 1; hits.append((r["id"], r["status"], fam.get(r["id"], "-"), v, k, lam, grp, U, q, rr))
        else: c[("r | b", r["status"])] += 1
        break
print(sorted(c.items()))
for h in hits:
    if h[1] != "none": print(*h)
