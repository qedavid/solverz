"""A1 controls: every `exists` row in A1's scope (S1 hypotheses), and all open rows for the scope count."""
import csv, collections, sys
from common import PROB, parse_key
from a1 import analyse
st = collections.Counter()
for r in csv.DictReader(open(PROB / "instances.csv", encoding="utf-8", newline="")):
    if r["status"] not in ("exists", "open"):
        continue
    v, k, lam, inv = parse_key(r["key"])
    if k - lam <= 0 or v > 500:
        continue
    res = analyse(r["key"], ENUMCAP=0 if r["status"] == "open" else 3_000_000)
    for p, d in res.items():
        if isinstance(d, str):
            continue
        st[r["status"]] += 1
        if r["status"] == "exists":
            print(r["id"], r["key"], d, flush=True)
print(dict(st))
