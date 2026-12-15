"""R157: what Johnson v1.2 moves among the cases not settled here, against v1.1 (argv[1] = P2 folder)."""
import csv, sys
from collections import Counter
from pathlib import Path
P2 = Path(sys.argv[1])
rd = lambda p: list(csv.DictReader((P2 / p).open(encoding="utf-8"), delimiter="\t"))
j11 = {r["key"]: r for r in rd("data/census/johnson-v1.1.tsv")}
j12 = {r["key"]: r for r in rd("data/census/johnson-v1.2.tsv")}
cases = rd("data/cases.tsv")
ref = [r for r in cases if r["gordon_v2.0"] == "Open"]
moved = [r for r in ref if j11[r["key"]]["verdict"] == "open" and j12[r["key"]]["verdict"] != "open"]
print("v1.2-new decisions among open in v2.0:", len(moved), Counter(r["census"] for r in moved))
def others(r):
    return [c for c in r["claims"].split(";") if c and not c.startswith("johnson:") and c.split(":")[1] in ("exists", "none")]
ns_moved = [r for r in moved if r["census"] == "not-settled"]
print("  not settled, now Johnson-decided:", len(ns_moved), "of them decided by no other source:", sum(not others(r) for r in ns_moved))
print("  their evidence in v1.2:", Counter(j12[r["key"]]["evidence"] for r in ns_moved))
ns = [r for r in ref if r["census"] == "not-settled"]
print("not settled: v1.1 evidence -> v1.2 evidence", Counter((j11[r["key"]]["evidence"], j12[r["key"]]["evidence"]) for r in ns if j11[r["key"]]["evidence"] != j12[r["key"]]["evidence"]))
print("all open in v2.0: v1.1 -> v1.2 evidence changes", Counter((j11[r["key"]]["evidence"], j12[r["key"]]["evidence"]) for r in ref if j11[r["key"]]["evidence"] != j12[r["key"]]["evidence"]))
print("first_version changes", Counter((j11[k]["first_version"], j12[k]["first_version"]) for k in j12 if j11[k]["first_version"] != j12[k]["first_version"]))
print("verdict changes", Counter((j11[k]["verdict"], j12[k]["verdict"]) for k in j12 if j11[k]["verdict"] != j12[k]["verdict"]))
