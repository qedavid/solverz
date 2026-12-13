"""R145: the sentence after Proposition blockquot ("For difference sets the parameters that these propositions
exclude are excluded by Turyn's exponent bound").  For every case of instances.csv settled by the block
propositions (Lean modules FibreRows, FibreQuotRows): p, a with n = p^(2a), the Sylow p-subgroup U, and whether
Turyn's bound for difference sets, p^a <= |U| / exp U, fails.
Usage: python turyn_rows.py <instances.csv>
"""
import csv, re, sys, math
rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
for r in rows:
    m = re.search(r"SignedDifferenceSets\.(\w+)", r["lean"] or "")
    if not m or m.group(1) not in ("FibreRows", "FibreQuotRows"):
        continue
    v, k, lam, dims = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"]).groups()
    v, k, lam = int(v), int(k), int(lam)
    dims = [int(x) for x in dims.split(",")]
    n = k - lam
    p = next(q for q in range(2, n + 1) if n % q == 0)
    a2 = round(math.log(n, p))
    assert p ** a2 == n and a2 % 2 == 0
    a = a2 // 2
    parts = []
    for d in dims:
        e = 0
        while d % p == 0:
            d //= p
            e += 1
        if e:
            parts.append(p ** e)
    U = math.prod(parts)
    c = U // max(parts)
    isds = k * (k - 1) == lam * (v - 1)
    print(f"{r['id']:7s} ({v},{k},{lam}) {dims}: n = {p}^{2*a}, U = {parts}, |U|/exp U = {c}, p^a = {p**a}: "
          f"signed bound p^a <= 2c {'holds' if p**a <= 2*c else 'FAILS'}, difference-set bound p^a <= c "
          f"{'holds' if p**a <= c else 'fails'}; {m.group(1)}; k(k-1) = lam(v-1): {isds}")
