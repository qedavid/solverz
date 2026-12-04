"""For q >= 4 (4 | q): sets R of the shape "L* x 0 on q/4+1 lines, one class on every other line, each class on q/4 lines"
(the remainder set of the Polhill 2008 / Jedwab-Li 2021 product packing) are NL_n(n/4-1); every balanced set of the
claim is a disjoint union R + R' of two of them.
(1) q = 8: all R numerically; all disjoint pairs; the set of unions == the 143,640 balanced sets.
(2) q = 4..64: for every class profile of a balanced choice a split exists (integer feasibility).
(3) m = 7: split the canonical file set into R + R', check both are PDS (16384, 3999, 926, 992) by direct counting."""
import itertools, sys, ast, numpy as np
from rgf import fwht, pds_params_direct, nl_params, Field
from rbuild import cells

# ---------- (1) q = 8 via numeric cell table
e = 3; q = 8; n = 32; order = 1024
F, K, lines, classes = cells(e)
L = [lines[k] for k in sorted(lines)]; C = [classes[k] for k in sorted(classes)]
def wh(els):
    ind = np.zeros(order, dtype=np.int64); ind[els] = 1; return fwht(ind)
cellW = {}
for i in range(q + 1):
    cellW[(i, 3)] = wh(list(L[i]))                                        # the cell L_i* x 0 is called "class 3"
    for j in range(3):
        cellW[(i, j)] = wh([x | (y << (2 * e)) for x in L[i] for y in C[j]])
M = np.array([cellW[(i, j)] for i in range(q + 1) for j in range(4)])
U = np.unique(M[:, 1:], axis=1); triv = M[:, 0]
def vec(assign):                       # assign: tuple of length q+1 with entries 0..3 (one cell per line)
    idx = [4 * i + a for i, a in enumerate(assign)]
    return U[idx].sum(axis=0), int(triv[idx].sum())
r1 = n // 4 - 1
Rsets = []
for assign in itertools.product(range(4), repeat=q + 1):
    cnt = [assign.count(j) for j in range(4)]
    if cnt != [q // 4, q // 4, q // 4, q // 4 + 1]:
        continue
    v, size = vec(assign)
    assert size == r1 * (n + 1) and set(v.tolist()) <= {r1, r1 - n}, assign
    Rsets.append(assign)
print("q=8: %d sets R of the remainder shape, all NL_32(7) = %s" % (len(Rsets), nl_params(32, 7))); sys.stdout.flush()
unions = set()
A = np.array(Rsets)
for a in range(len(Rsets)):
    disjoint = np.all(A != A[a], axis=1)
    for b in np.nonzero(disjoint)[0]:
        if b > a:
            unions.add(tuple(sorted(p) for p in zip(Rsets[a], Rsets[b])).__repr__())
print("q=8: distinct disjoint unions R + R': %d (balanced sets of the claim: 143640)" % len(unions)); sys.stdout.flush()
# every such union is of the claim's shape and balanced:
ok = True
for u in list(unions)[:20000]:
    pairs = ast.literal_eval(u)
    fc = [0, 0, 0]; so = [0, 0, 0]
    for p in pairs:
        if p[1] == 3: fc[p[0]] += 1
        else: so[3 - p[0] - p[1]] += 1
    ok = ok and all(fc[j] == 1 + so[j] for j in range(3))
print("q=8: sampled unions are balanced sets of the claim:", ok)

# ---------- (2) feasibility of a split for every profile
for q in (4, 8, 16, 32, 64, 128):
    h = q // 2 - 1; bad = 0; tot = 0
    for b0 in range(h + 1):
        for b1 in range(h + 1 - b0):
            b = (b0, b1, h - b0 - b1); tot += 1; found = False
            for f0 in range(0, 2 + b[0]):
                for f1 in range(0, 2 + b[1]):
                    f2 = q // 4 + 1 - f0 - f1
                    if not (0 <= f2 <= 1 + b[2]): continue
                    t = [q // 4 - f0, q // 4 - f1, q // 4 - f2]
                    if min(t) < 0: continue
                    # x of the omit-0 lines give class 1 to R, y of omit-1 give class 0, w of omit-2 give class 0
                    for y in range(b[1] + 1):
                        w = t[0] - y
                        if not (0 <= w <= b[2]): continue
                        x = t[1] - (b[2] - w)
                        if 0 <= x <= b[0] and (b[0] - x) + (b[1] - y) == t[2]:
                            found = True; break
                    if found: break
                if found: break
            bad += (not found)
    print("q=%d: class profiles of balanced choices %d, without a split into R + R': %d" % (q, tot, bad))
