"""Lane 2: list every \\cite in the P2 sources (tex and generators) and every refs.bib key.

Usage: python -I cites.py <P2 folder> <out.tsv>
Writes one row per citation: file, line, key, optional note, and the source line (trimmed).
Prints keys used but not in refs.bib, and bib keys never cited.
"""
import re
import sys
from pathlib import Path

p2 = Path(sys.argv[1])
out = Path(sys.argv[2])
files = sorted(list(p2.glob("main.tex")) + list(p2.glob("sections/*.tex")) + list(p2.glob("figures/*.tex"))
               + list(p2.glob("*.py")) + list(p2.glob("data/**/*.py")))
cite_re = re.compile(r"\\(?:cite|citet|citep|nocite)\s*(?:\[([^\]]*)\])?\s*\{\{?([^}]*)\}")
rows = []
used = {}
for f in files:
    for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
        s = line.lstrip()
        if f.suffix == ".tex" and s.startswith("%"):
            continue
        for m in cite_re.finditer(line):
            note = m.group(1) or ""
            for k in m.group(2).split(","):
                k = k.strip().strip("{}")
                if not k or "{" in k:
                    continue
                rows.append((str(f.relative_to(p2)), i, k, note, line.strip()[:300]))
                used.setdefault(k, []).append(f"{f.name}:{i}")
bib = (p2 / "refs.bib").read_text(encoding="utf-8")
keys = re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib)
with out.open("w", encoding="utf-8") as fh:
    for r in rows:
        fh.write("\t".join(map(str, r)) + "\n")
print("citations:", len(rows), "distinct keys:", len(used), "bib entries:", len(keys))
print("used, not in bib:", sorted(set(used) - set(keys)))
print("in bib, never cited in sources:", sorted(set(keys) - set(used)))
dups = {k for k in keys if keys.count(k) > 1}
print("duplicate bib keys:", sorted(dups))
