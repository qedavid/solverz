"""Refuter's own build of the claimed set. Lines are labelled by x^(q-1), classes by y^5 (no logarithms)."""
import random
from rgf import Field, primitive_polys


def cells(e, mod_big=None, mod16=None):
    q = 1 << e
    pb = primitive_polys(2 * e)
    p16 = primitive_polys(4)
    F = Field(2 * e, mod_big if mod_big else pb[-1])      # deliberately the LAST primitive polynomial
    K = Field(4, mod16 if mod16 else p16[-1])
    line_of = {}
    for x in range(1, F.size):
        line_of[x] = F.power(x, q - 1)
    labels = sorted(set(line_of.values()))
    assert len(labels) == q + 1
    lines = {lab: [x for x in range(1, F.size) if line_of[x] == lab] for lab in labels}
    assert all(len(v) == q - 1 for v in lines.values())
    cls_of = {y: K.power(y, 5) for y in range(1, 16)}
    clabels = sorted(set(cls_of.values()))
    assert len(clabels) == 3
    classes = {c: [y for y in range(1, 16) if cls_of[y] == c] for c in clabels}
    assert all(len(v) == 5 for v in classes.values())
    return F, K, lines, classes


def random_balanced(e, rng):
    """Returns (first: lineindex -> classindex, second: lineindex -> omitted classindex), indices into sorted label lists."""
    q = 1 << e
    idx = list(range(q + 1))
    rng.shuffle(idx)
    nsec = q // 2 - 1
    sec, fst = idx[:nsec], idx[nsec:]
    second = {i: rng.randrange(3) for i in sec}
    b = [sum(1 for v in second.values() if v == j) for j in range(3)]
    cl = [j for j in range(3) for _ in range(1 + b[j])]
    assert len(cl) == len(fst) == q // 2 + 2
    rng.shuffle(cl)
    first = dict(zip(fst, cl))
    return first, second


def build_set(e, first, second, lines, classes):
    """Element (x, y) is encoded as x + (y << 2e)."""
    L = [lines[k] for k in sorted(lines)]
    C = [classes[k] for k in sorted(classes)]
    S = []
    for i, c in first.items():
        ys = [0] + C[c]
        S += [x | (y << (2 * e)) for x in L[i] for y in ys]
    for i, o in second.items():
        ys = [y for j in range(3) if j != o for y in C[j]]
        S += [x | (y << (2 * e)) for x in L[i] for y in ys]
    assert len(S) == len(set(S))
    return S
