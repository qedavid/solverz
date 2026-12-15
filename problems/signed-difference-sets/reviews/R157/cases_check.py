"""R157: recount Table 5 / gordonVerified / first records from papers/P2/data/cases.tsv (argv[1] = P2 folder)."""
import csv, sys
from collections import Counter
from pathlib import Path
P2 = Path(sys.argv[1])
rows = list(csv.DictReader((P2 / "data/cases.tsv").open(encoding="utf-8"), delimiter="\t"))
print("rows", len(rows), "cols", list(rows[0].keys()))
print("v1.2 x v2.0", Counter((r["gordon_v1.2"], r["gordon_v2.0"]) for r in rows).most_common(12))
ref = [r for r in rows if r["gordon_v2.0"] == "Open"]
print("open in v2.0", len(ref))
print("status among ref", Counter(r["status"] for r in ref))
print("solution among ref", Counter(r["solution"] for r in ref))
print("lean nonempty among ref", Counter(bool(r["lean"]) for r in ref))
settled = [r for r in ref if r["solution"] and r["lean"]]
print("settled (solution & lean)", len(settled), Counter(r["status"] for r in settled))
ver = [r for r in ref if r["lean"] and not r["solution"]]
print("lean, not solution (verified?)", len(ver), Counter(r["status"] for r in ver))
rest = [r for r in ref if not r["lean"]]
print("no lean", len(rest), Counter(r["status"] for r in rest))
print("solution but no lean:", sum(1 for r in ref if r["solution"] and not r["lean"]))
print("first_public among settled", Counter(r["first_public"] for r in settled))
print("sets first among settled exists", Counter(r["first_public"] for r in settled if r["status"] == "exists"))
# v2.0-decided after v1.2 open
dec = [r for r in rows if r["gordon_v1.2"] == "Open" and r["gordon_v2.0"] != "Open"]
print("v1.2 open, v2.0 decided", len(dec), Counter((bool(r["solution"]), bool(r["lean"]), r["status"]) for r in dec))
g = [r for r in dec if not r["solution"] and r["lean"]]
for r in g: print("  ", r["id"], r["key"], r["status"], r["gordon_v2.0"], r["first_public"], r["lean"][:80], "|", r["claims"][:80])
print("census col", Counter(r["census"] for r in ref).most_common(20))
print("compiled_here", Counter(r["compiled_here"] for r in ref).most_common(5))
