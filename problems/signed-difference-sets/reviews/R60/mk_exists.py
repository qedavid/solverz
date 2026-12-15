"""Control: every 'exists' row (and every row with a known object) with an eligible rigid pair; all pairs, r <= 5,
|H~| <= maxord. A pair all-NONE on such a row would be a false kill."""
import sys, math, mine, gen
T = mine.table()
maxord = int(sys.argv[1]); out = sys.argv[2]
ids = []
for i, r in T.items():
    if r["status"] != "exists": continue
    v, k, lam, fac = mine.parse_key(r["key"]); n = k - lam
    if mine.isqrt_exact(n) is None or n < 4 or mine.isqrt_exact(k + lam * (v - 1)) is None: continue
    ids.append(i)
print("exists rows with n square", len(ids))
print("jobs", gen.write_jobs(ids, out, maxord))
