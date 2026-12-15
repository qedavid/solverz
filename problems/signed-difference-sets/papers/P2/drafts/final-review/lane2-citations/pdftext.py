"""Lane 2: extract the text of a downloaded (untrusted) PDF with PyMuPDF, one page per form feed.

Usage: python -I pdftext.py <in.pdf> <out.txt>
Prints the page count and every line that starts a numbered statement (Theorem 3.1, Lemma 2, Table 1, ...),
with its page, so pinpoint citations can be checked against the source.
"""
import re
import sys

import fitz

sys.stdout.reconfigure(encoding="utf-8")

doc = fitz.open(sys.argv[1])
pages = [p.get_text() for p in doc]
with open(sys.argv[2], "w", encoding="utf-8") as f:
    f.write("\f".join(pages))
print("pages:", len(pages))
pat = re.compile(r"^\s*(Theorem|Lemma|Proposition|Corollary|Definition|Remark|Result|Conjecture|Example|Table|"
                 r"Construction|Problem|Fact|Claim|Observation)\s+([A-Z]?\d+(?:\.\d+)*[a-z]?|[A-Z])\b(.{0,70})")
for i, t in enumerate(pages, 1):
    for line in t.splitlines():
        m = pat.match(line)
        if m:
            print(f"p{i}: {m.group(1)} {m.group(2)}{m.group(3)}")
