"""Target's forms (cases 2, 3: f odd) vs Huczynska-Johnson arXiv:2201.07553v3 Thm 7.4 (Lehmer), entries (i,0);
their x = a = 1 (mod 4), so x = -X, a = -A. Coefficients (q, x, y, a, b, 1); y sign free."""
import numpy as np
forms = np.load("../signed-lehmer/forms.npy")
HJ = {2: {0: (1,-2,0,0,0,-15), 4: (1,-2,0,0,0,-15), 1: (1,2,0,4,0,-7), 5: (1,2,0,4,0,-7),
          2: (1,-2,0,-8,0,-7), 6: (1,-2,0,-8,0,-7), 3: (1,2,0,4,0,-7), 7: (1,2,0,4,0,-7)},
      3: {0: (1,-10,0,-8,0,-15), 4: (1,-10,0,-8,0,-15), 1: (1,2,16,4,0,-7), 5: (1,2,16,4,0,-7),
          2: (1,6,0,0,0,-7), 6: (1,6,0,0,0,-7), 3: (1,2,-16,4,0,-7), 7: (1,2,-16,4,0,-7)}}
for c in (2, 3):
    for sy in (1, -1):
        bad = [(i, forms[c, i, 0].tolist()) for i, (pp, x, y, a, b, one) in HJ[c].items()
               if not np.array_equal(forms[c, i, 0], [pp, -x, sy * y, -a, b, one])]
        print("case", c, "y sign", sy, "mismatches", bad)
