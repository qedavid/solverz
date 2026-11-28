"""Copies the search records of the worked open case into worked-N280.tsv (one value per line, with its source file).

python extract_worked.py [MAIN_SCRATCH]. Inputs are exploration outputs outside this folder (the main folder's scratch and
this worktree's kernel-cost estimate); the copy is what numbers_open.py reads, so the paper does not depend on scratch.
"""
import csv
import json
import re
import sys
from pathlib import Path

CASE = "N280"
HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parents[3]
MAIN_SCRATCH = Path(sys.argv[1] if len(sys.argv) > 1 else
                    "F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch")
CUT_RUNS = ["ideator/2026-11-15-search/b1.tsv", "ideator/2026-11-15-search/b1c.tsv", "ideator/2026-11-15-search/b1d.tsv"]
METRIC_RUN = "ideator/2026-11-17-deeper/F2-cutsearch/results.tsv"
SPECTRAL_RUN = "ideator/2026-11-17-deeper/F4-missed/a3gap/first.jsonl"
COST = PROBLEM / "scratch" / "kernel-cost" / "cost.tsv"
OUT = HERE / "worked-N280.tsv"


def field(line: str, name: str) -> str:
    m = re.search(rf"\b{name}=([\d.]+)", line)
    if not m:
        raise ValueError(f"{name} missing in: {line}")
    return m[1].rstrip(".s")


def main() -> None:
    rows = []
    for rel in CUT_RUNS:  # lattice closing of the mod-q branch tree on the multiplier orbits
        line = next(l for l in (MAIN_SCRATCH / rel).open(encoding="utf-8") if l.startswith(CASE + "\t"))
        rec = Path(rel).stem
        rows += [(rel, rec, "status", line.split("\t")[1]), (rel, rec, "closed_nodes", field(line, "closed_nodes")),
                 (rel, rec, "run_seconds", field(line, "run"))]
    line = next(l for l in (MAIN_SCRATCH / METRIC_RUN).open(encoding="utf-8") if l.startswith(CASE + "\t"))
    cols = line.rstrip("\n").split("\t")
    rows += [(METRIC_RUN, "metric", "outcome", cols[3]), (METRIC_RUN, "metric", "closed_nodes", field(line, "closed_nodes")),
             (METRIC_RUN, "metric", "second_engine", "not run" if "second engine: not run" in line else "run")]
    rec = next(json.loads(l) for l in (MAIN_SCRATCH / SPECTRAL_RUN).open(encoding="utf-8") if f'"id": "{CASE}"' in l)
    rows += [(SPECTRAL_RUN, "spectral", "status", rec["status"]), (SPECTRAL_RUN, "spectral", "rank", rec["spec"]["rank"]),
             (SPECTRAL_RUN, "spectral", "lattices", rec["spec"]["lattices"]),
             (SPECTRAL_RUN, "spectral", "nodes", rec["spec"]["nodes"]), (SPECTRAL_RUN, "spectral", "wall_seconds", rec["wall"])]
    cost = next(r for r in csv.DictReader(COST.open(encoding="utf-8"), delimiter="\t") if r["id"] == CASE)
    rows += [("scratch/kernel-cost/cost.tsv", "cost", "method", cost["method"]),
             ("scratch/kernel-cost/cost.tsv", "cost", "est_hours", cost["est_hours"])]
    with OUT.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["source", "record", "field", "value"])
        w.writerows(rows)


if __name__ == "__main__":
    main()
