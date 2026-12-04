import math, csv
import mine
T = mine.table()
H92 = {}
for r in csv.DictReader(open(mine.MAIN + "/scratch/handover/rows/H92.tsv", encoding="utf-8"), delimiter="\t"):
    H92[r["id"]] = r
assert sorted(H92) == sorted(mine.ROWS29), (sorted(H92), len(H92))
for i in mine.ROWS29:
    t = T[i]
    v, k, lam, fac = mine.parse_key(t["key"])
    n = k - lam
    s2 = k + lam * (v - 1)
    s = mine.isqrt_exact(s2)
    q = mine.isqrt_exact(n)
    same = t["key"] == H92[i]["key"]
    print(i, t["key"], t["status"], "keyeq" if same else "KEY-DIFF", "n=%d s=%s q=%s gcd(v,n)=%d" % (n, s, q, math.gcd(v, n)),
          "k%%2=%d s%%2=%s" % (k % 2, None if s is None else s % 2), "type", mine.ptype(fac), "|", t["evidence"][:60])
