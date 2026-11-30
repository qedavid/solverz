"""m = 7: split the canonical file set S (scratch/nl/member_m7_S.txt) into two disjoint sets R, R' of the
Polhill/Jedwab-Li remainder shape and check each is a PDS (16384, 3999, 926, 992) = NL_128(31) on every shift."""
import ast, numpy as np
from rgf import Field, pds_params_direct, nl_params, fwht
head, els = [], []
for l in open("../nl/member_m7_S.txt"):
    (head if l.startswith("#") else els).append(l)
S = set(int(l) for l in els if l.strip())
first = ast.literal_eval(head[2].split("):", 1)[1].strip()); second = ast.literal_eval(head[3].split("):", 1)[1].strip())
e = 5; q = 32
F = Field(10, 0x409); K = Field(4, 0x13)
# R gets: L* x 0 on Z (9 first-kind lines, 3 of each class), the class on the other 9 first-kind lines, one class per second-kind line
byc = {j: sorted(i for i, c in first.items() if c == j) for j in range(3)}
Z = set(byc[0][:3] + byc[1][:3] + byc[2][:3]); Zp = set(first) - Z
cellR = {}                                   # line -> cell (0,1,2 = class, 3 = zero cell) taken by R
cellRp = {}
for i in Z: cellR[i] = 3; cellRp[i] = first[i]
for i in Zp: cellR[i] = first[i]; cellRp[i] = 3
x, y, w = 2, 3, 2
om = {j: sorted(i for i, o in second.items() if o == j) for j in range(3)}
for t, i in enumerate(om[0]): cellR[i] = 1 if t < x else 2
for t, i in enumerate(om[1]): cellR[i] = 0 if t < y else 2
for t, i in enumerate(om[2]): cellR[i] = 0 if t < w else 1
for i, o in second.items(): cellRp[i] = 3 - o - cellR[i]
def build(cell):
    out = set()
    for xx in range(1, 1024):
        i = F.dlog[xx] % 33; c = cell[i]
        if c == 3: out.add(xx)
        else: out |= {xx | (yy << 10) for yy in range(1, 16) if K.dlog[yy] % 3 == c}
    return out
R = build(cellR); Rp = build(cellRp)
print("cells of R  (line: cell, 3 = zero cell):", dict(sorted(cellR.items())))
print("cell counts R:", [list(cellR.values()).count(j) for j in range(4)], " R':", [list(cellRp.values()).count(j) for j in range(4)])
print("R and R' disjoint:", not (R & Rp), "; R + R' == S (file):", (R | Rp) == S, "; sizes", len(R), len(Rp))
for name, X in (("R", R), ("R'", Rp)):
    k, lam, mu = pds_params_direct(sorted(X), 1 << 14)
    ind = np.zeros(1 << 14, dtype=np.int64); ind[sorted(X)] = 1
    W = fwht(ind)
    print("%s: |.|=%d, counts on the set %s, off the set %s, Walsh off 0 %s; NL_128(31) = %s" % (name, k, sorted(lam), sorted(mu), sorted(set(W[1:].tolist())), nl_params(128, 31)))
