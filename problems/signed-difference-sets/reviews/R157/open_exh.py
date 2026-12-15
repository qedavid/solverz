"""R157: label E among the cases not settled here; those decided in no source; Johnson's answers on them; and Table 5's
not-settled rows from the claims column (cases.tsv, data/open/searches.tsv; argv[1] = P2 folder)."""
import csv, sys
from collections import Counter
from pathlib import Path
P2 = Path(sys.argv[1])
rd = lambda p: list(csv.DictReader((P2 / p).open(encoding="utf-8"), delimiter="\t"))
cases = rd("data/cases.tsv")
ns = [r for r in cases if r["census"] == "not-settled"]
recs = {}
for x in rd("data/open/searches.tsv"):
    recs.setdefault(x["id"], []).append(x)
exh = {r["id"] for r in ns if any(x["kind"] == "exhaustive" for x in recs.get(r["id"], []))}
def cl(r):
    return {c.split(":")[0]: (c.split(":")[1], c.split(":")[2]) for c in r["claims"].split(";") if c}
union = [r for r in ns if not any(v in ("exists", "none") for v, e in cl(r).values())]
print("not settled", len(ns), "labelled E", len(exh), "decided in no source", len(union),
      "of them E", sum(r["id"] in exh for r in union))
print("Johnson on E:", Counter(cl(r).get("johnson", ("open", ""))[0] for r in ns if r["id"] in exh))
# Table 5's rows: the strongest evidence among the other sources' decided claims
RANK = ["lean", "set-verified", "set", "replay", "paper", "written", "computed", "sketch", "claim"]
best = Counter()
for r in ns:
    ev = [e for v, e in cl(r).values() if v in ("exists", "none")]
    best[min(ev, key=RANK.index) if ev else "open"] += 1
print("not settled by best evidence:", dict(best))
# union-open parameter sets and the smallest; cases not settled below its v and who decides them
import re
par = lambda k: tuple(int(x) for x in re.match(r"SDS\((\d+),(-?\d+),(-?\d+),", k).groups())
trip = {par(r["key"]) for r in union}
minv = min(t[0] for t in trip)
small = min(union, key=lambda r: (par(r["key"]), r["key"]))
below = [r for r in ns if par(r["key"])[0] < minv]
print("union triples", len(trip), "min v", minv, "smallest", small["key"], "not settled below:", len(below),
      Counter(cl(r).get("johnson", ("open", ""))[0] for r in below))
bands = Counter(min(par(r["key"])[0] // 100, 4) for r in union)
print("union by band of 100:", sorted(bands.items()))
