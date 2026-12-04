"""List exists rows (instances.csv) with 4 | n and 9 | n (shape p = 2, q = 3 possible). Own code."""
import csv, re, sys, math
WT = sys.argv[1]
rows = []
with open(WT + "/instances.csv", encoding="utf-8") as f:
    for r in csv.DictReader(f):
        m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"])
        v, k, lam = int(m[1]), int(m[2]), int(m[3]); ms = [int(t) for t in m[4].split(",")]
        n = k - lam
        if r["status"] == "exists" and n > 0 and n % 36 == 0:
            rows.append((r["id"], v, k, lam, ms, n, r["solution"], r["lean"][:60]))
for x in rows: print(*x)
print(len(rows))
