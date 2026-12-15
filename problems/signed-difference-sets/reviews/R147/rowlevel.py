"""R147: rows of Appendix D whose first group of names (the theorems that should 'state it as printed') consists only
of row-level tests: statements over `Grp ms`, a `Row`/certificate structure, or hypotheses that are Boolean
computations (`= true`). Heuristic; the flagged rows were then read by hand.

Run from the problem folder: python reviews/R147/rowlevel.py > reviews/R147/rowlevel.out
"""
import re
from pathlib import Path

stmts = {}
for b in re.split(r"^===== ", Path("reviews/R147/stmt-all.out").read_text(encoding="utf-8"), flags=re.M)[1:]:
    stmts[b.splitlines()[0]] = b
ROWLEVEL = re.compile(r"Grp ms|Grp x|\bRow\b|Cert\b|= true|RowOK|RowOk|LinkRow|CosetRow|onGrp|Kills\b")
for line in Path("papers/P2/sections/appendix.tex").read_text(encoding="utf-8").splitlines():
    m = re.match(r"^(\S+~\\ref\{([^}]*)\}) & (.*)\\\\$", line)
    if not m or "not formalized" in line or "in the form of" in line:
        continue
    first = m.group(3).split(";")[0]
    names = [re.sub(r"\\allowbreak\s*", "", n).replace(r"\_", "_") for n in re.findall(r"\\lean\{([^}]*)\}", first)]
    flagged = [n for n in names if n in stmts and ROWLEVEL.search(stmts[n].split("\n", 2)[-1])]
    if names and len(flagged) == len(names):
        print(m.group(2), "|", ", ".join(names))
