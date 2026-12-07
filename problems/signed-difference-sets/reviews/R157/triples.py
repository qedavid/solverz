"""R157: of the parameter sets of our 457 sets, those with no set on another group in version 2.0 or the literature
(cases.tsv; argv[1] = P2 folder)."""
import csv, re, sys
from collections import defaultdict
from pathlib import Path
rows = list(csv.DictReader((Path(sys.argv[1]) / "data/cases.tsv").open(encoding="utf-8"), delimiter="\t"))
par = lambda k: tuple(int(x) for x in re.match(r"SDS\((\d+),(-?\d+),(-?\d+),", k).groups())
ours = [r for r in rows if r["census"] == "ours" and r["status"] == "exists"]
trip = {par(r["key"]) for r in ours}
by = defaultdict(list)
for r in rows:
    by[par(r["key"])].append(r)
def elsewhere(t, v2_only):
    for r in by[t]:
        if r["census"] == "ours": continue
        if r["gordon_v2.0"] in ("Yes", "All"): return True
        if not v2_only and r["census"] == "published" and r["status"] == "exists": return True
    return False
print("sets", len(ours), "triples", len(trip), "no set elsewhere (v2.0 + literature):",
      sum(not elsewhere(t, False) for t in trip), "(v2.0 only):", sum(not elsewhere(t, True) for t in trip))
