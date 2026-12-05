"""Local import closure of the Lean files cited for our cases, in build order, with line and byte counts.
Usage: python -I closure.py <Johnson lean package dir> <cases.tsv>  -> prints the closure; writes closure.txt here."""
import csv
import re
import sys
from pathlib import Path

PKG, CASES = Path(sys.argv[1]), Path(sys.argv[2])
OUT = Path(__file__).resolve().parent / "closure.txt"
IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)

# module name -> file: Mathmine.* under the root, the formal-* folders are srcDirs (module = file stem)
mods: dict[str, Path] = {}
for f in PKG.rglob("*.lean"):
    rel = f.relative_to(PKG)
    if rel.parts[0].startswith("formal-"):
        mods[".".join(rel.with_suffix("").parts[1:])] = f
    elif rel.parts[0] == "Mathmine":
        mods[".".join(rel.with_suffix("").parts)] = f

with CASES.open(encoding="utf-8") as fh:
    cited = sorted({r["file"] for r in csv.DictReader(fh, delimiter="\t") if r["file"]})
roots = [Path(c).stem for c in cited]
order, seen, external = [], set(), set()
def visit(m: str) -> None:
    if m in seen:
        return
    seen.add(m)
    for i in IMPORT.findall(mods[m].read_text(encoding="utf-8")):
        if i in mods:
            visit(i)
        else:
            external.add(i.split(".")[0])
    order.append(m)
for r in roots:
    visit(r)
lines = sum(mods[m].read_text(encoding="utf-8").count("\n") for m in order)
size = sum(mods[m].stat().st_size for m in order)
with OUT.open("w", encoding="utf-8", newline="\n") as fh:
    for m in order:
        fh.write(f"{m}\t{mods[m].relative_to(PKG).as_posix()}\t{mods[m].stat().st_size}\n")
print(f"cited files {len(cited)}, closure {len(order)} modules, {lines} lines, {size} bytes; external roots {sorted(external)}")
