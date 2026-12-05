"""R148: the Introduction's numbers recomputed from the baseline data and data/cases.tsv (no code of the paper imported)."""
import csv, io, subprocess, sys
from collections import Counter
from pathlib import Path

PROBLEM = Path(__file__).resolve().parents[2]
TAG = "signed-difference-sets/p2-baseline-6"
txt = subprocess.run(["git", "show", f"{TAG}:./instances.csv"], cwd=PROBLEM, check=True, capture_output=True,
                     encoding="utf-8").stdout
rows = list(csv.DictReader(io.StringIO(txt)))
opened = [r for r in rows if r["source"].startswith("Open")]
hewu = [r for r in opened if not r["lean"] and ("He-Wu" in r["evidence"] or "He–Wu" in r["evidence"])]
ours = [r for r in opened if r["lean"] and r["solution"]]
print("rows", len(rows), "open", len(opened), "hewu", len(hewu), "after", len(opened) - len(hewu))
print("ours", len(ours), Counter(r["status"] for r in ours), "share", round(100 * len(ours) / (len(opened) - len(hewu)), 2))
rest = [r for r in opened if r not in hewu and not (r["lean"] and r["solution"])] if False else None
left = len(opened) - len(hewu) - len(ours)
print("left by Theorem 1.1", left)
cases = {r["id"]: r for r in csv.DictReader((PROBLEM / "papers/P2/data/cases.tsv").open(encoding="utf-8"), delimiter="\t")}
fp = Counter(cases[r["id"]]["first_public"] for r in ours)
print("first public record of our cases:", dict(fp))
fpe = Counter(cases[r["id"]]["first_public"] for r in ours if r["status"] == "exists")
fpn = Counter(cases[r["id"]]["first_public"] for r in ours if r["status"] == "none")
print(" exists:", dict(fpe)); print(" none:", dict(fpn))
# cases of ours that no other source decides at all
def others(r): return [c.split(":")[0] for c in cases[r["id"]]["claims"].split(";") if c]
print("ours decided by no other source:", sum(1 for r in ours if not others(r)))
print("ours also decided by:", Counter(s for r in ours for s in set(others(r))))
# parameter sets of our sets
import re
tr = {tuple(map(int, re.match(r"SDS\((-?\d+),(-?\d+),(-?\d+)", r["key"]).groups())) for r in ours if r["status"] == "exists"}
print("parameter sets of our sets:", len(tr))
# bands of still open
import collections
