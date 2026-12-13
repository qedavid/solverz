"""Print the text lines of given PDF pages with page and line numbers (lines = distinct baselines)."""
import sys, fitz
pdf, first, last = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
doc = fitz.open(pdf)
for pno in range(first - 1, last):
    page = doc[pno]
    spans = []
    for b in page.get_text("dict")["blocks"]:
        for l in b.get("lines", []):
            for s in l["spans"]:
                if s["text"].strip():
                    spans.append((round(s["bbox"][3]), s["bbox"][0], s["text"], s["size"]))
    spans.sort()
    rows = []
    for y, x, t, sz in spans:
        if rows and abs(rows[-1][0] - y) <= 4 and sz > 8 or (rows and abs(rows[-1][0] - y) <= 2):
            rows[-1][1].append((x, t))
        else:
            rows.append([y, [(x, t)]])
    print(f"===== page {pno+1} (label {page.get_label()}) =====")
    for i, (y, parts) in enumerate(rows, 1):
        parts.sort()
        print(f"{pno+1}.{i:02d} y={y}: " + " ".join(t for _, t in parts))
