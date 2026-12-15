"""Read Arasu-Hollon 2013 Table 14 (PDF pages 228-232) from its text spans -> ah_table.tsv (G, n, k, mark, page).
python -P -E ah_table.py <pdf>; G as invariant-factor-free list of cyclic factors '2,2,16'; mark '' = blank (open).
Names like Z_2^5 are read from sub/superscript spans (smaller font; superscript above the baseline)."""
import collections
import math
import os
import sys

import fitz

KS = [4, 9, 16, 25, 36, 49, 64, 81, 100]
HERE = os.path.dirname(os.path.abspath(__file__))
BIG = 8.0  # main font 8.7, sub/superscripts 6.4
PAGES = range(23, 28)  # 0-based: journal pages 228-232


def spans(page):
    for b in page.get_text("dict")["blocks"]:
        for ln in b.get("lines", []):
            for s in ln["spans"]:
                t = s["text"].strip()
                if t:
                    yield (s["bbox"][0] + s["bbox"][2]) / 2, s["origin"][1], s["size"], t


def parse_name(parts, base):
    """parts: (x, y, size, text) left of the first column, sorted by x. Returns the list of cyclic factors."""
    factors, cur = [], None
    for x, y, size, t in parts:
        if size >= BIG:
            for ch in t:
                if ch == "Z":
                    cur = {"m": "", "e": ""}
                    factors.append(cur)
        else:
            assert cur is not None, parts
            if y < base - 1:
                cur["e"] += t
            else:
                cur["m"] += t
    out = []
    for f in factors:
        out += [int(f["m"])] * (int(f["e"]) if f["e"] else 1)
    return out


def main():
    d = fitz.open(sys.argv[1])
    out = []
    for pi in PAGES:
        S = list(spans(d[pi]))
        y_hdr = next(y for x, y, sz, t in S if t == "=4")
        cols = {}
        for x, y, sz, t in S:
            if abs(y - y_hdr) < 2:
                for tok in t.replace("=", " ").split():
                    if tok.isdigit() and int(tok) in KS:
                        cols[int(tok)] = x
        assert len(cols) == 9, (pi, cols)
        x_first = min(cols.values()) - 15
        rows = collections.defaultdict(list)
        for s in S:
            if s[1] > y_hdr + 3 and s[2] >= BIG:
                rows[round(s[1])].append(s)
        for yb in sorted(rows):
            big = rows[yb]
            if not any(t.startswith("Z") for x, y, sz, t in big if x < x_first):
                continue
            base = big[0][1]
            parts = sorted([s for s in S if s[0] < x_first and abs(s[1] - base) < 5], key=lambda s: (s[0], s[1]))
            ms = parse_name(parts, base)
            marks = {}
            for x, y, sz, t in big:
                if x >= x_first:
                    k = min(KS, key=lambda kk: abs(cols[kk] - x))
                    assert abs(cols[k] - x) < 14, (ms, t, x, cols)
                    marks[k] = marks.get(k, "") + t
            n = math.prod(ms)
            for k in KS:
                out.append((",".join(map(str, ms)), n, k, marks.get(k, ""), pi + 205))
    with open(os.path.join(HERE, "ah_table.tsv"), "w", encoding="utf-8") as f:
        f.write("G\tn\tk\tmark\tpage\n")
        for r in out:
            f.write("\t".join(map(str, r)) + "\n")
    groups = sorted({(r[1], r[0]) for r in out})
    ins = [r for r in out if r[2] <= r[1]]
    print("groups", len(groups), "rows", len(out) // 9)
    print("cells k<=n", len(ins), collections.Counter(r[3] for r in ins))


main()
