"""Figure 1 (p. 21): the (54,38,2) set on Z2 x Z3^3, read from the PDF glyph positions; check D, Z, T and the split."""
from sds import *
cols0 = [179.0, 190.3, 201.7, 217.3, 228.6, 240.0, 255.5, 266.9, 278.2]
cols1 = [319.3, 330.7, 342.0, 357.6, 368.9, 380.3, 395.9, 407.2, 418.5]
rowsT = [513.9, 525.2, 536.6]; rowsB = [596.0, 607.4, 618.8]
import os, fitz  # PyMuPDF: read the sign glyphs of Figure 1 (PDF page 21) with their positions
_pdf = fitz.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'P2-review.pdf'))
glyphs = []
for _b in _pdf[20].get_text('rawdict')['blocks']:
    for _l in _b.get('lines', []):
        for _s in _l['spans']:
            for _c in _s['chars']:
                if _c['c'] in '+\u2212' and 480 < _c['bbox'][1] < 630:
                    x0, y0, x1, y1 = _c['bbox']
                    glyphs.append('%.1f %.1f %s' % ((y0 + y1) / 2, (x0 + x1) / 2, '+' if _c['c'] == '+' else '-'))
def near(v, lst):
    i = min(range(len(lst)), key=lambda j: abs(lst[j] - v)); assert abs(lst[i] - v) < 1.5, (v, lst); return i
D = {}; Z = {}; T = {}
for line in glyphs:
    if not line.strip(): continue
    y, x, s = line.split(); y = float(y); x = float(x); val = 1 if s == '+' else -1
    top = y < 570
    rows = rowsT if top else rowsB
    r = near(y, rows)
    if x < 300:
        c = near(x, cols0); layer = 0
    else:
        c = near(x, cols1); layer = 1
    k = (c // 3, r, c % 3)  # (grid y1, row y2, column y3)
    if top: D[(layer,) + k] = val
    elif layer == 0: Z[k] = val
    else: T[k] = val
print('D params', sds_params(D, (2, 3, 3, 3)))
print('Z params', sds_params(Z, (3, 3, 3)))
print('T params', sds_params(T, (3, 3, 3)))
ok = all(D.get((0,) + y, 0) == Z.get(y, 0) + T.get(y, 0) and D.get((1,) + y, 0) == Z.get(y, 0) - T.get(y, 0)
         for y in elements((3, 3, 3)))
print('split D(0,y)=Z+T, D(1,y)=Z-T:', ok, ' disjoint supports:', not (set(Z) & set(T)))
print('s =', sum(D.values()))
