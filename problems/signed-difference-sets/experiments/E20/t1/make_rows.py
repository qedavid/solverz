"""ah_table.tsv -> rows.tsv: every AH Table 14 cell k <= n as SDS(n, k, 0, invariant factors).
Status: Y/+/K exists; blank open, except the 19 cyclic blanks (Gordon's CW table: No) and Tan 2016 Table 4 (none)."""
import csv
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from common import invariant_factors, key  # noqa: E402

EXISTS_MARKS = {"Y", "+", "K"}
NONE_MARKS = {".", "N"}
TAN4 = {("2,2,11", 9), ("2,2,2,11", 9), ("2,2,23", 9), ("2,4,11", 9), ("2,2,19", 25), ("2,2,11", 36),
        ("2,2,23", 36), ("2,4,11", 36), ("3,27", 49), ("2,32", 64), ("2,2,23", 81)}

out = {"exists": [], "open": [], "none": []}
for r in csv.DictReader(open(os.path.join(HERE, "ah_table.tsv"), encoding="utf-8"), delimiter="\t"):
    n, k, g, mk = int(r["n"]), int(r["k"]), r["G"], r["mark"]
    if k > n:
        continue
    ms = invariant_factors([int(x) for x in g.split(",")])
    if mk in EXISTS_MARKS:
        st = "exists"
    elif mk in NONE_MARKS:
        st = "none"
    else:
        assert mk == "", mk
        st = "none" if (g, k) in TAN4 or "," not in g else "open"
    out[st].append((f"AH-[{g}]-{k}", key(n, k, 0, ms), st, mk or "blank"))
assert sum(1 for g, k in TAN4 if any(r[0] == f"AH-[{g}]-{k}" for r in out["none"])) == 11
with open(os.path.join(HERE, "rows.tsv"), "w", encoding="utf-8") as f:
    f.write("id\tkey\tstatus\tmark\n")
    for st in ("exists", "open", "none"):
        for r in out[st]:
            f.write("\t".join(r) + "\n")
print({s: len(v) for s, v in out.items()})
