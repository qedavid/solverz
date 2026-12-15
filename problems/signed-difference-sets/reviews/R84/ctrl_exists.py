"""Control: every exists row with p odd and a pair with L > 1; chan_ref must never call it dead."""
import math, collections
from common_ref import rows, primes, tan_units
import chan_ref
st = collections.Counter(); bad = []
for i, x in rows().items():
    if x["status"] != "exists": continue
    v, n = x["v"], x["k"] - x["lam"]
    if n <= 0 or math.gcd(v, n) == 1: continue
    if not any(p > 2 for p in primes(math.gcd(v, n))): continue
    for res in chan_ref.run(i, cap=300_000):
        if res[2] == "CAP": st["cap"] += 1; continue
        st["list"] += 1
        if res[-1] == 0: bad.append((i, x["ds"], res))
        print(i, x["ds"], (v, x["k"], x["lam"]), res, flush=True)
print(st, "dead exists rows:", bad)
