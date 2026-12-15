import sys, time
import numpy as np
from grp import Ab
from fmilp import classes
from pmilp import solve_piece
N = Ab([3, 3, 9]); cls = classes(N); C = len(cls)
m, sg, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
own = [i for i in range(C) if m >> i & 1]
t = time.time()
A, st = solve_piece(N, cls, own, sg, float(sys.argv[4]), seed=seed)
print(m, sg, "own", len(own), "seed", seed, "status", st, "found" if A is not None else "none", round(time.time() - t, 1), flush=True)
