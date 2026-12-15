"""Compare forms.npy (cases 2, 3: f odd) with the full f-odd order-8 table of Huczynska-Kalayci arXiv:2605.19596v1,
appendix (after Braendstaetter-Meidl 2008 and Storer 1967, Lemma 30), as read off the arXiv HTML on 2026-12-01.
Their normalization x = a = 1 (mod 4); ours X = -x, A = -a; y, b up to one global sign each per case."""
import numpy as np, itertools
forms = np.load("../signed-lehmer/forms.npy")   # columns (q, X, Y, A, B, 1)
G = {"A": "00 40 44", "B": "01 37 54", "C": "02 26 64", "D": "03 15 74", "E": "04", "F": "05 14 73",
     "G": "06 24 62", "H": "07 34 51", "I": "10 33 41 45 50 77", "J": "11 30 43 47 55 70",
     "K": "12 27 36 53 65 71", "L": "13 16 25 63 72 75", "M": "17 23 35 52 61 76",
     "N": "20 22 42 46 60 66", "O": "21 31 32 56 57 67"}
# (q, x, y, a, b, 1) coefficients; column 0: 2 quartic, column 1: not
T = {"A": ((1,-2,0,0,0,-15), (1,-10,0,-8,0,-15)), "B": ((1,2,16,-4,0,1), (1,2,0,-4,-16,1)),
     "C": ((1,6,-16,8,0,1), (1,-2,16,0,0,1)), "D": ((1,2,-16,-4,0,1), (1,2,0,-4,-16,1)),
     "E": ((1,-18,0,0,0,1), (1,6,0,24,0,1)), "F": ((1,2,16,-4,0,1), (1,2,0,-4,16,1)),
     "G": ((1,6,16,8,0,1), (1,-2,-16,0,0,1)), "H": ((1,2,-16,-4,0,1), (1,2,0,-4,16,1)),
     "I": ((1,2,0,4,0,-7), (1,2,16,4,0,-7)), "J": ((1,2,0,4,0,-7), (1,2,-16,4,0,-7)),
     "K": ((1,-6,0,4,16,1), (1,2,0,-4,0,1)), "L": ((1,2,0,-4,0,1), (1,-6,0,4,0,1)),
     "M": ((1,-6,0,4,-16,1), (1,2,0,-4,0,1)), "N": ((1,-2,0,-8,0,-7), (1,6,0,0,0,-7)),
     "O": ((1,2,0,-4,0,1), (1,-6,0,4,0,1))}
cells = sorted((int(s[0]), int(s[1])) for g in G.values() for s in g.split())
assert len(cells) == 64 and len(set(cells)) == 64
for case, col in ((2, 0), (3, 1)):
    best = None
    for sy, sb in itertools.product((1, -1), repeat=2):
        bad = []
        for L, g in G.items():
            q, x, y, a, b, one = T[L][col]
            ours = (q, -x, sy * y, -a, sb * b, one)      # in (q, X, Y, A, B, 1): x = -X, a = -A, y = sy Y, b = sb B
            for s in g.split():
                i, j = int(s[0]), int(s[1])
                if tuple(forms[case, i, j]) != ours: bad.append((L, s, tuple(forms[case, i, j]), ours))
        if best is None or len(bad) < len(best[2]): best = (sy, sb, bad)
    print("case", case, "signs (y, b) =", best[:2], "mismatching cells:", len(best[2]))
    for m in best[2][:20]: print("   ", m)
