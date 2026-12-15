"""Compare the target's fitted forms (cases 0, 1: f even) with Li-Momihara arXiv:2507.18045 Table 1 (after Lehmer):
coefficients of (p, x, y, a, b, 1), x = 1 (mod 4), a = 1 (mod 4); target uses X = -x, A = -A (X, A = 3 mod 4)."""
import numpy as np
forms = np.load("../signed-lehmer/forms.npy")  # (q, X, Y, A, B, 1)
T = {  # (i,j): (quartic, not quartic), as (p, x, y, a, b, 1)
 (0,0): ((1,-18,0,-24,0,-23), (1,6,0,0,0,-23)),
 (0,1): ((1,2,16,4,16,-7), (1,2,0,4,0,-7)), (0,2): ((1,6,16,0,0,-7), (1,-2,-16,-8,0,-7)),
 (0,3): ((1,2,-16,4,16,-7), (1,2,0,4,0,-7)), (0,4): ((1,-2,0,8,0,-7), (1,-10,0,0,0,-7)),
 (0,5): ((1,2,16,4,-16,-7), (1,2,0,4,0,-7)), (0,6): ((1,6,-16,0,0,-7), (1,-2,-8*0-8*0-0+16*0+0,-8,0,-7)),
 (0,7): ((1,2,-16,4,-16,-7), (1,2,0,4,0,-7)), (1,2): ((1,2,0,-4,0,1), (1,-6,0,4,0,1)),
 (1,3): ((1,-6,0,4,0,1), (1,2,0,-4,-16,1)), (1,4): ((1,2,0,-4,0,1), (1,2,16,-4,0,1)),
 (1,5): ((1,2,0,-4,0,1), (1,2,-16,-4,0,1)), (1,6): ((1,-6,0,4,0,1), (1,2,0,-4,16,1)),
 (2,4): ((1,-2,0,0,0,1), (1,6,0,8,0,1)), (2,5): ((1,2,0,-4,0,1), (1,-6,0,4,0,1))}
T[(0,6)] = (T[(0,6)][0], (1,-2,16,-8,0,-7))
for c in (0, 1):
    best = None
    for sy in (1, -1):
        for sb in (1, -1):
            bad = []
            for (i, j), rows in T.items():
                pp, x, y, a, b, one = rows[c]
                want = np.array([pp, -x, sy * y, -a, sb * b, one])  # in (q, X, Y, A, B, 1)
                if not np.array_equal(forms[c, i, j], want): bad.append(((i, j), forms[c, i, j].tolist(), want.tolist()))
            if best is None or len(bad) < len(best[2]): best = (sy, sb, bad)
    print("case", c, "best signs (y, b):", best[:2], "mismatches:", best[2])
