"""R157: the settled cases with two primes dividing gcd(v,n), by family and status (cases.tsv; argv[1] = P2 folder)."""
import csv, math, re, sys
from collections import Counter
from pathlib import Path
rows = list(csv.DictReader((Path(sys.argv[1]) / "data/cases.tsv").open(encoding="utf-8"), delimiter="\t"))
def nprimes(m):
    c, d = 0, 2
    while d * d <= m:
        if m % d == 0:
            c += 1
            while m % d == 0: m //= d
        d += 1
    return c + (m > 1)
def two(key):
    v, k, lam = (int(x) for x in re.match(r"SDS\((\d+),(\d+),(-?\d+),", key).groups())
    return nprimes(math.gcd(v, k - lam)) >= 2
ref = [r for r in rows if r["gordon_v2.0"] == "Open" and two(r["key"])]
print("two primes, open in v2.0:", len(ref), Counter(r["census"] for r in ref))
s = [r for r in ref if r["census"] == "ours"]
print("settled by status", Counter(r["status"] for r in s))
print("settled by family", Counter(r["sieve_family"] for r in s).most_common())
print("top criteria", Counter(r["sieve_criterion"] for r in s).most_common(8))
