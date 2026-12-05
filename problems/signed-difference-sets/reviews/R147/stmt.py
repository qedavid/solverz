"""R147: prints the doc comment and statement (up to `:=`) of each given Lean name, found in the library's sources
under its namespace. Run from the problem folder: python reviews/R147/stmt.py <name> ... >> reviews/R147/stmt.out
"""
import re
import sys
from pathlib import Path

LEAN = Path("lean/SignedDifferenceSets")
NS = re.compile(r"^\s*namespace\s+(\S+)")
SEC = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable)\s+)*section\b")
END = re.compile(r"^\s*end\b")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure)\s+([^\s(:{\[]+)")
_files = None


def files():
    global _files
    if _files is None:
        _files = [(p, p.read_text(encoding="utf-8", errors="replace").splitlines()) for p in LEAN.rglob("*.lean")
                  if "Rows" not in p.as_posix() or "N" in p.stem]
    return _files


def find(full: str):
    for p, lines in files():
        stack = []
        for i, line in enumerate(lines):
            code = line.split("--")[0]
            if m := NS.match(code):
                stack.append(m.group(1).split("."))
            elif SEC.match(code):
                stack.append([])
            elif END.match(code):
                if stack:
                    stack.pop()
            elif m := DECL.match(code):
                name = ".".join([c for s in stack for c in s] + [m.group(1)])
                if name == full:
                    j = i
                    while j > 0 and (lines[j - 1].strip().startswith(("/--", "-/")) or lines[j - 1].startswith("  ")
                                     or lines[j - 1].strip().endswith("-/") or "/--" in lines[j - 1]):
                        j -= 1
                        if "/--" in lines[j]:
                            break
                    out = lines[j:i]
                    for l in lines[i:]:
                        out.append(l)
                        if ":=" in l or l.rstrip().endswith(" where"):
                            break
                    return p, i + 1, "\n".join(out)
    return None


for n in sys.argv[1:]:
    r = find("SignedDifferenceSets." + n)
    print(f"===== {n}")
    print("NOT FOUND" if r is None else f"{r[0].as_posix()}:{r[1]}\n{r[2]}")
