"""Locate snippets in the PDF: page and line (line = text baseline index on the page, top margin 84 pt, 14.35 pt per line)."""
import sys, fitz
doc = fitz.open(sys.argv[1])
for snip in sys.argv[2:]:
    hits = []
    for pno in range(3, 10):
        for r in doc[pno].search_for(snip):
            hits.append((pno + 1, round((r.y1 - 84) / 14.35) + 1))
    print(f"{snip!r}: {hits}")
