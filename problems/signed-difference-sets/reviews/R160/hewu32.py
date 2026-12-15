"""Of the 189 cases excluded by no other test of Table 13 (Sylow 66, cube 123): how many does He and Wu's Thm 3.2
(a prime p with odd v_p(n), and m | exp G, m > 1, p not dividing m, with p^j = -1 mod m) already exclude?"""
import csv, re, math
key = {r["id"]: r for r in csv.DictReader(open("papers/P2/data/cases.tsv", encoding="utf-8"), delimiter="\t")}
def fac(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def selfconj(p, m):
    if math.gcd(p, m) != 1: return False
    x = p % m
    for _ in range(m + 1):
        if x == (m - 1) % m: return True
        x = x * p % m
    return False
for name in ("sylow", "cube"):
    ids = open(f"scratch/audit/R160/{name}_unique.txt").read().split()
    hit, triv = [], 0
    for i in ids:
        v, k, lam, ms = re.match(r"SDS\((-?\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)", key[i]["key"]).groups()
        v, k, lam = int(v), int(k), int(lam); ms = list(map(int, ms.split(","))); n = k - lam
        e = 1
        for x in ms: e = e * x // math.gcd(e, x)
        divs = [d for d in range(2, e + 1) if e % d == 0]
        if v % 2 == 0 and math.isqrt(n) ** 2 != n: triv += 1
        if any(a % 2 and any(selfconj(p, m) for m in divs) for p, a in fac(n).items()):
            hit.append((i, key[i]["census"]))
    print(name, len(ids), "v even, n not a square:", triv, "| He-Wu Thm 3.2 applies:", len(hit),
          "of them settled here:", sum(c == "ours" for _, c in hit))
