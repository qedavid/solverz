# Exact counts of integral joins (Z3 thresholds), per (q, r, U, eps, delta).
import sys, os, time
sys.path.insert(0, os.path.dirname(__file__))
from zcheck import count2 as count
cases = [((7, 3), [[2], [2, 2], [4], [2, 4], [2, 2, 2], [4, 4], [2, 2, 4], [2, 2, 2, 2]]),
         ((13, 3), [[2], [2, 2], [2, 2, 2]]), ((37, 3), [[2], [2, 2], [2, 2, 2]]),
         ((19, 3), [[2], [2, 2], [4], [2, 4], [2, 2, 2], [4, 4], [2, 2, 4], [2, 2, 2, 2]]),
         ((31, 3), [[2], [2, 2], [4], [2, 4], [2, 2, 2]]), ((43, 3), [[2], [2, 2], [4], [2, 4], [2, 2, 2], [4, 4], [2, 2, 4]]),
         ((11, 7), [[2], [2, 2], [4], [2, 4], [2, 2, 2], [2, 2, 2, 2]]),
         ((3, 11), [[2], [2, 2], [4], [2, 4], [2, 2, 2]]), ((5, 11), [[2], [2, 2], [2, 2, 2]])]
only = sys.argv[1] if len(sys.argv) > 1 else None
for (q, r), Us in cases:
    if only and only != "%d,%d" % (q, r): continue
    for U in Us:
        row = []
        t0 = time.time()
        for eps in (1, -1):
            for same in (True, False):
                n, nl = count(U, q, r, eps, eps if same else -eps, cap=10**7)
                row.append(n)
        print("q", q, "r", r, "U", U, "[eps+ same, eps+ opp, eps- same, eps- opp]", row, "%.1fs" % (time.time() - t0), flush=True)
