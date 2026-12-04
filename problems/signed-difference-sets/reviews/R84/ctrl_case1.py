"""Positive control for case1_p3.solve: exists rows (instances.csv) with p = 3 | gcd(v, n), r prime, r != 3,
r not dividing n, L > 1, small fibre; the solver must find a fixed F whenever a stored object's contraction is fixed.
Reports per row the solver's count; rows whose stored object is case I must have F >= 1."""
import math, sys
from common_ref import rows, primes, tan_units
from case1_p3 import solve
seen = set()
for i, x in rows().items():
    if x["status"] != "exists": continue
    v, k, lam = x["v"], x["k"], x["lam"]; n = k - lam
    if n <= 0 or v % 3 or n % 3: continue
    for r in primes(v):
        if r == 3 or n % r == 0: continue
        if len({T % r for T in tan_units(3, r, n)}) < 2: continue
        c = v // (3 * r)
        if c > 3 or (v, k, lam, r) in seen: continue
        seen.add((v, k, lam, r))
        res = solve(v, k, lam, r, cap=300_000)
        print(i, (v, k, lam), "r", r, "c", c, {a: res[a] for a in ("leaves", "capped", "channels", "F")}, flush=True)
