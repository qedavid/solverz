"""R147: the labelled statements whose text changed between a base commit and the working tree (sections/*.tex).

Run from the problem folder: python reviews/R147/changed.py <base> > reviews/R147/changed.out
"""
import re
import subprocess
import sys
from pathlib import Path

SEC = Path("papers/P2/sections")
BEGIN = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary|example|result|remark)(d?)\}")
LABEL = re.compile(r"\\label\{([^}]*)\}")


def blocks(text: str) -> dict[str, str]:
    out, lines = {}, text.splitlines()
    for i, line in enumerate(lines):
        m = BEGIN.search(line)
        if not m:
            continue
        lab = LABEL.search(line) or (LABEL.search(lines[i + 1]) if i + 1 < len(lines) else None)
        if not lab:
            continue
        body = []
        for l in lines[i:]:
            body.append(l)
            if re.search(r"\\end\{" + m.group(1) + r"d?\}", l):
                break
        out[lab.group(1)] = m.group(1) + m.group(2) + "\n" + "\n".join(body)
    return out


base = sys.argv[1]
for f in sorted(SEC.glob("*.tex")):
    r = subprocess.run(["git", "show", f"{base}:./{f.as_posix()}"], capture_output=True, encoding="utf-8")
    a, b = blocks(r.stdout if r.returncode == 0 else ""), blocks(f.read_text(encoding="utf-8"))
    for lab in b:
        if lab not in a:
            print(f"{f.stem}\tNEW\t{lab}\t{b[lab].splitlines()[0]}")
        elif a[lab] != b[lab]:
            kind = "ENV" if a[lab].splitlines()[0] != b[lab].splitlines()[0] else "TEXT"
            print(f"{f.stem}\t{kind}\t{lab}\t{a[lab].splitlines()[0]} -> {b[lab].splitlines()[0]}")
    for lab in a:
        if lab not in b:
            print(f"{f.stem}\tGONE\t{lab}")
