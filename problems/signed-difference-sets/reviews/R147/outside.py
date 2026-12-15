"""R147: the open cases (data/census/open.tsv minus those settled) that appear in a Lean file outside the root's import
closure at the baseline tag (a list entry <id, [...], k, lam> or a declaration n<id>_...), against \openLeanOutside.

Run from the problem folder: python reviews/R147/outside.py > reviews/R147/outside.out
"""
import csv
import io
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "papers" / "P2" / "data" / "method"))
import stats  # noqa: E402

REF = "signed-difference-sets/p2-baseline-6"
commit = stats.git("rev-parse", REF + "^{commit}").strip()
inst = {r["id"]: r for r in csv.DictReader(io.StringIO(stats.git("show", f"{commit}:./instances.csv")))}
open_ids = {i for i, r in inst.items() if r["status"] == "open"}
files, by_sha = stats.imports_of(commit)
imports, ids = {}, {}
ENTRY = re.compile(r"⟨(\d+), \[[\d, ]*\], \d+, -?\d+⟩")
NAME = re.compile(r"\b[nN](\d+)_\w*|\bN(\d+)\b")
for sha, raw in stats.blobs(list(by_sha)):
    found = {int(x) for x in ENTRY.findall(raw)} | {int(a or b) for a, b in NAME.findall(raw)}
    for mod in by_sha[sha]:
        imports[mod] = [i for i in stats.IMPORT.findall(raw) if i.startswith(stats.ROOT)]
        ids[mod] = found
clo = stats.closure(imports)
outside = {f"N{i}" for m in ids if m not in clo for i in ids[m]}
hit = sorted(open_ids & outside, key=lambda s: int(s[1:]))
print(len(open_ids), "open cases at the tag;", len(hit), "of them named in a file outside the root:")
print(" ".join(hit))
opens = {r["id"]: r for r in csv.DictReader(open("papers/P2/data/open/open.tsv", encoding="utf-8"), delimiter="\t")} \
    if Path("papers/P2/data/open/open.tsv").exists() else {}
