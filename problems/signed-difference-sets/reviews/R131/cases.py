"""The open cases whose best claim (census.py `best`) is Lean, which sources give that Lean claim, and for Johnson's the
theorems and files his rows-to-theorems.tsv cites. Replicates census.py's claim logic for the Lean class only.
Usage: python -I cases.py <problem dir> <Johnson lean package dir>  -> writes cases.tsv next to this script."""
import csv
import sys
from pathlib import Path

PROB, PKG = Path(sys.argv[1]), Path(sys.argv[2])
OUT = Path(__file__).resolve().parent / "cases.tsv"
NONE, EXISTS = "none", "exists"
DECIDED = (NONE, EXISTS)
LEAN = "lean"
PROOFXIV_A_LEAN = "Lean"  # census.py
PROOFXIV_B_LITERATURE = {"eq343", "c99"}  # census.py


def tsv(p: Path) -> list[dict]:
    with p.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


census = PROB / "papers" / "P2" / "data" / "census"
lean_by: dict[str, dict[str, str]] = {}  # key -> source -> verdict, Lean claims only
def add(src: str, key: str, verdict: str) -> None:
    if verdict in DECIDED:
        lean_by.setdefault(key, {})[src] = verdict

for r in tsv(PROB / "reviews" / "R118" / "claude_cases.tsv"):
    if r["theirs"] == EXISTS or PROOFXIV_A_LEAN in r["tier"]:
        add("proofxivA", r["key"], r["theirs"])
for r in tsv(PROB / "reviews" / "R118" / "gpt_rows.tsv"):
    if r["cat"] not in PROOFXIV_B_LITERATURE:
        add("proofxivB", r["key"], NONE)
for r in tsv(census / "johnson-v1.1.tsv"):
    if r["evidence"] == LEAN:
        add("johnson", r["key"], r["verdict"])
for r in tsv(PROB / "reviews" / "R121" / "4ndrxxs-cases.tsv"):
    add("4ndrxxs", r["key"], r["their_status"])

cites: dict[str, list[tuple[str, str]]] = {}
for r in tsv(PKG / "rows-to-theorems.tsv"):
    cites.setdefault(r["row_key"], []).append((r["declaration"], r["file"]))

open_now = tsv(census / "open.tsv")
rows = [(r["id"], r["key"]) for r in open_now if r["key"] in lean_by]
with OUT.open("w", encoding="utf-8", newline="\n") as f:
    f.write("id\tkey\tlean_sources\tjohnson_only\tdeclaration\tfile\n")
    for i, k in rows:
        srcs = sorted(lean_by[k])
        only = srcs == ["johnson"]
        for d, fl in cites.get(k, [("", "")]) if "johnson" in srcs else [("", "")]:
            f.write(f"{i}\t{k}\t{','.join(srcs)}\t{'yes' if only else 'no'}\t{d}\t{fl}\n")
j = [k for _, k in rows if "johnson" in lean_by[k]]
print("open cases:", len(open_now), "best claim Lean:", len(rows))
print("with a Johnson Lean claim:", len(j), "Johnson the only Lean source:",
      sum(sorted(lean_by[k]) == ["johnson"] for _, k in rows))
print("Johnson citations for them:", sum(len(cites.get(k, [])) for k in j),
      "cases without a citation:", [k for k in j if k not in cites])
print("verdicts of Johnson's:", {v: sum(lean_by[k]["johnson"] == v for k in j) for v in DECIDED})
