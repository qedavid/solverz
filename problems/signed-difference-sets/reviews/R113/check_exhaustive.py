"""Exhaustive checks at q = 2, 4, 8 with a NUMERIC cell-by-character table (no closed formulas):
(a) every way to give each line one of the 6 types (first kind with class c / second kind with omitted class o):
    the set is NL_n(n/2-2) exactly when the kind counts are q/2+2, q/2-1 and the classes are balanced?
(b) q = 2, 4: every union of the cells L_i* x C_j, L_i* x 0, 0 x C_j."""
import itertools, sys, numpy as np
from math import comb, factorial
from rgf import fwht
from rbuild import cells

def cell_table(e):
    q = 1 << e; n = 4 * q; order = n * n
    F, K, lines, classes = cells(e)
    L = [lines[k] for k in sorted(lines)]; C = [classes[k] for k in sorted(classes)]
    names, rows = [], []
    def add(name, els):
        ind = np.zeros(order, dtype=np.int64); ind[els] = 1
        names.append(name); rows.append(fwht(ind))
    for i in range(q + 1):
        for j in range(3):
            add(("LC", i, j), [x | (y << (2 * e)) for x in L[i] for y in C[j]])
        add(("L0", i), list(L[i]))
    for j in range(3):
        add(("0C", j), [y << (2 * e) for y in C[j]])
    M = np.array(rows)                      # cells x characters, column 0 = trivial character
    triv = M[:, 0].copy()
    U = np.unique(M[:, 1:], axis=1)         # distinct nontrivial character columns
    return q, n, names, triv, U

def formula_count(q):
    h = q // 2 - 1
    tot = 0
    for b0 in range(h + 1):
        for b1 in range(h + 1 - b0):
            b2 = h - b0 - b1
            tot += factorial(h) // (factorial(b0) * factorial(b1) * factorial(b2)) * \
                   factorial(q // 2 + 2) // (factorial(1 + b0) * factorial(1 + b1) * factorial(1 + b2))
    return comb(q + 1, h) * tot

for e in (1, 2, 3):
    q, n, names, triv, U = cell_table(e)
    r = n // 2 - 2; k = r * (n + 1)
    pos = {nm: t for t, nm in enumerate(names)}
    # (a) six types per line
    types = [("F", c) for c in range(3)] + [("S", o) for o in range(3)]
    def type_vec(i, ty):
        if ty[0] == "F":
            idx = [pos[("LC", i, ty[1])], pos[("L0", i)]]
        else:
            idx = [pos[("LC", i, j)] for j in range(3) if j != ty[1]]
        return U[idx].sum(axis=0), triv[idx].sum()
    per_line = [[type_vec(i, ty) for ty in types] for i in range(q + 1)]
    good = 0; good_balanced = 0; balanced_total = 0; bad_balanced = 0
    for combo in itertools.product(range(6), repeat=q + 1) if e < 3 else [None]:
        if combo is None:
            break
        vec = sum(per_line[i][t][0] for i, t in enumerate(combo)); size = sum(per_line[i][t][1] for i, t in enumerate(combo))
        isnl = size == k and set(vec.tolist()) <= {r, r - n}
        nf = [sum(1 for t in combo if t == c) for c in range(3)]; ns = [sum(1 for t in combo if t == 3 + o) for o in range(3)]
        bal = all(nf[j] == 1 + ns[j] for j in range(3))
        balanced_total += bal; good += isnl; good_balanced += (isnl and bal); bad_balanced += (bal and not isnl)
    if e == 3:
        # meet in the middle over lines 0..3 and 4..8, vectorised
        left = list(itertools.product(range(6), repeat=4)); right = list(itertools.product(range(6), repeat=5))
        LV = np.array([sum(per_line[i][t][0] for i, t in enumerate(c)) for c in left]); LS = np.array([sum(per_line[i][t][1] for i, t in enumerate(c)) for c in left])
        RV = np.array([sum(per_line[4 + i][t][0] for i, t in enumerate(c)) for c in right]); RS = np.array([sum(per_line[4 + i][t][1] for i, t in enumerate(c)) for c in right])
        def counts(c):
            return [sum(1 for t in c if t == j) for j in range(6)]
        LC_ = np.array([counts(c) for c in left]); RC_ = np.array([counts(c) for c in right])
        for a in range(len(left)):
            V = RV + LV[a]; sz = RS + LS[a]
            isnl = (sz == k) & np.all((V == r) | (V == r - n), axis=1)
            cc = RC_ + LC_[a]
            bal = np.all(cc[:, :3] == 1 + cc[:, 3:], axis=1)
            balanced_total += int(bal.sum()); good += int(isnl.sum()); good_balanced += int((isnl & bal).sum()); bad_balanced += int((bal & ~isnl).sum())
    print("q=%d (a) six types per line, %d assignments: NL sets %d, balanced %d, NL and balanced %d, balanced but not NL %d; formula count %d"
          % (q, 6 ** (q + 1), good, balanced_total, good_balanced, bad_balanced, formula_count(q))); sys.stdout.flush()
    # (b) all unions of cells
    if e <= 2:
        ncell = len(names)
        half = ncell // 2
        A = np.array([[(s >> t) & 1 for t in range(half)] for s in range(1 << half)], dtype=np.int64)
        B = np.array([[(s >> t) & 1 for t in range(ncell - half)] for s in range(1 << (ncell - half))], dtype=np.int64)
        AV = A @ U[:half]; AS = A @ triv[:half]; BV = B @ U[half:]; BS = B @ triv[half:]
        found = []
        for a in range(len(A)):
            V = BV + AV[a]; sz = BS + AS[a]
            hit = np.nonzero((sz == k) & np.all((V == r) | (V == r - n), axis=1))[0]
            for b in hit:
                found.append((a, int(b)))
        # classify: how many are of the six-type shape
        shape = 0
        for a, b in found:
            bits = [(a >> t) & 1 for t in range(half)] + [(b >> t) & 1 for t in range(ncell - half)]
            ok = all(bits[pos[("0C", j)]] == 0 for j in range(3))
            for i in range(q + 1):
                al = sum(bits[pos[("LC", i, j)]] for j in range(3)); z = bits[pos[("L0", i)]]
                ok = ok and ((al, z) in ((1, 1), (2, 0)))
            shape += ok
        print("q=%d (b) all %d unions of the %d cells: NL_%d(%d) sets %d, of the six-type shape %d" % (q, 1 << ncell, ncell, n, r, len(found), shape)); sys.stdout.flush()
