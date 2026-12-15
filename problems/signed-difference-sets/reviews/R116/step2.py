"""Step 2 checks (exact integer arithmetic):
 (A) the line formula, exhaustively: for every class label a, every u of step 1 and every j in Z49 the
     function 7E(x, y) = [y = j mod 7] * T_u((j - y)/7 - a x) has chi_{a',b}(7E) = 49 * tau_b(u zeta49^j)
     on the class of chi_a (a' = a b, 7 !| b) and 0 on every other character (other classes, order <= 7).
     By uniqueness of Fourier inversion this is the formula 7 D = sigma + sum_a T_{u_a}(r_a - a x - m).
 (B) real sets: O66, O67 (C7^3, n = 196): every chi(D) is 7 u zeta_7^j, u in {±2, ±b^2, ±bc^2};
     O500, O501 (C7 x C49, n = 98): every order-49 class is 7 u zeta_49^j, u in {±b, ±bc}; the line
     formula reproduces D exactly; classes per line.
"""
import os, sys, itertools
import numpy as np
import cyc

OBJ = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "objects")
X = np.arange(7)[:, None]
Y = np.arange(49)[None, :]


def char_vec(F, a, b):
    """chi_{a,b}(F) = sum F(x,y) zeta49^(7 a x + b y), as a vector mod x^49 - 1 (F: 7 x 49 ints)."""
    e = (7 * a * X + b * Y) % 49
    return np.bincount(e.ravel(), weights=F.ravel(), minlength=49).astype(np.int64)


def check_formula_exhaustive(units):
    bad = 0
    n = 0
    for a in range(7):
        for name, u in units.items():
            Tu = cyc.T(u)
            for j in range(49):
                F = np.zeros((7, 49), dtype=np.int64)
                for x in range(7):
                    for y in range(49):
                        if (y - j) % 7 == 0:
                            F[x, y] = Tu[(((j - y) // 7) - a * x) % 7]
                for a2 in range(7):
                    for b in range(49):
                        got = char_vec(F, a2, b)
                        if b % 7 and (a2 - a * b) % 7 == 0:
                            want = 49 * cyc.mul(cyc.lift7(cyc.galois(u, b % 7)), cyc.mono(49, b * j))
                        else:
                            want = np.zeros(49, dtype=np.int64)
                        n += 1
                        if not cyc.equal(got, want):
                            bad += 1
    return n, bad


def load(name):
    with open(os.path.join(OBJ, name), encoding="utf-8") as f:
        lines = [l.split() for l in f.read().strip().splitlines()]
    head, pts = lines[0], lines[1:]
    return head, [(tuple(int(t) for t in p[:-1]), 1 if p[-1] == "+" else -1) for p in pts]


def check_c7cubed(name):
    head, pts = load(name)
    D = np.zeros((7, 7, 7), dtype=np.int64)
    for g, s in pts:
        D[g] = s
    forms = {}
    for nm, u in cyc.UNITS196.items():
        for j in range(7):
            forms[tuple((lambda v: (v - v.min()).tolist())(7 * cyc.mul(u, cyc.mono(7, j))))] = nm
    cnt = {}
    A, B, C = np.meshgrid(range(7), range(7), range(7), indexing="ij")
    for a, b, c in itertools.product(range(7), repeat=3):
        if (a, b, c) == (0, 0, 0):
            continue
        e = (a * A + b * B + c * C) % 7
        v = np.bincount(e.ravel(), weights=D.ravel(), minlength=7).astype(np.int64)
        key = tuple((v - v.min()).tolist())
        nm = forms.get(key, "OTHER")
        cnt[nm] = cnt.get(nm, 0) + 1
    print(f"(B) {name} {' '.join(head)}: weight {len(pts)}, character types {dict(sorted(cnt.items()))}")


def check_c7c49(name):
    head, pts = load(name)
    D = np.zeros((7, 49), dtype=np.int64)
    for g, s in pts:
        D[g] = s
    sig = np.array([[sum(D[x, y0 + 7 * m] for m in range(7)) for y0 in range(7)] for x in range(7)])
    data = {}
    for a in range(7):
        v = char_vec(D, a, 1)
        found = [(nm, j) for nm, u in cyc.UNITS98.items() for j in range(49)
                 if cyc.equal(v, 7 * cyc.mul(cyc.lift7(u), cyc.mono(49, j)))]
        assert len(found) == 1, (a, found)
        data[a] = found[0]
    lines = {y0: [a for a in range(7) if data[a][1] % 7 == y0] for y0 in range(7)}
    err = 0
    for x in range(7):
        for y0 in range(7):
            for m in range(7):
                val = sig[x, y0]
                for a in lines[y0]:
                    nm, j = data[a]
                    val += cyc.T(cyc.UNITS98[nm])[((j - y0) // 7 - a * x - m) % 7]
                err += int(val != 7 * D[x, y0 + 7 * m])
    # order <= 7 characters: 7 u zeta_7^j too
    forms = {tuple((lambda v: (v - v.min()).tolist())(7 * cyc.mul(u, cyc.mono(7, j)))): nm
             for nm, u in cyc.UNITS98.items() for j in range(7)}
    low = {}
    for a in range(7):
        for b7 in range(7):
            if (a, b7) == (0, 0):
                continue
            v49 = char_vec(D, a, 7 * b7)
            v = np.array([v49[7 * i] for i in range(7)])
            assert v49.sum() == v.sum()
            nm = forms.get(tuple((v - v.min()).tolist()), "OTHER")
            low[nm] = low.get(nm, 0) + 1
    print(f"(B) {name} {' '.join(head)}: weight {len(pts)}; class data {data}")
    print(f"    classes per line y0: { {y0: len(v) for y0, v in lines.items()} }; "
          f"points where the line formula differs from 7D: {err} of 343; order-7 characters: {low}")
    return D, sig, data, lines


if __name__ == "__main__":
    n, bad = check_formula_exhaustive(cyc.UNITS196)
    print(f"(A) n = 196 units: {n} (function, character) pairs checked, {bad} mismatches")
    n, bad = check_formula_exhaustive(cyc.UNITS98)
    print(f"(A) n = 98 units: {n} (function, character) pairs checked, {bad} mismatches")
    check_c7cubed("O66.txt")
    check_c7cubed("O67.txt")
    check_c7c49("O500.txt")
    check_c7c49("O501.txt")
