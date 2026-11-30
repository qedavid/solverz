"""Random sets of the remainder shape (L* x 0 on q/4+1 lines, each class on q/4 lines) for q = 16, 32 are NL_n(n/4-1);
random disjoint pairs unite to NL_n(n/2-2); a non-disjoint or wrong-count variant fails."""
import random, numpy as np
from rgf import fwht, nl_params
from rbuild import cells
rng = random.Random(11)
for e in (4, 5):
    q = 1 << e; n = 4 * q; order = n * n
    F, K, lines, classes = cells(e)
    L = [lines[k] for k in sorted(lines)]; C = [classes[k] for k in sorted(classes)]
    def build(cell):
        S = []
        for i, c in enumerate(cell):
            ys = [0] if c == 3 else C[c]
            S += [x | (y << (2 * e)) for x in L[i] for y in ys]
        return S
    def spec(S):
        ind = np.zeros(order, dtype=np.int64); ind[S] = 1
        W = fwht(ind); return int(W[0]), sorted(set(W[1:].tolist()))
    base = [0] * (q // 4) + [1] * (q // 4) + [2] * (q // 4) + [3] * (q // 4 + 1)
    okR = okU = 0; T = 6
    for t in range(T):
        a = base[:]; rng.shuffle(a)
        okR += spec(build(a)) == ((n // 4 - 1) * (n + 1), [n // 4 - 1 - n, n // 4 - 1])
        # a second pattern differing on every line: rejection sampling
        while True:
            b = base[:]; rng.shuffle(b)
            if all(x != y for x, y in zip(a, b)): break
        okU += spec(build(a) + build(b)) == ((n // 2 - 2) * (n + 1), [-n // 2 - 2, n // 2 - 2])
    wrong = base[:]; wrong[0] = 1                     # class counts (q/4-1, q/4+1, q/4): must fail
    print("q=%d: remainder-shape sets NL_%d(%d): %d/%d; disjoint unions NL_%d(%d): %d/%d; wrong class counts: %s"
          % (q, n, n // 4 - 1, okR, T, n, n // 2 - 2, okU, T, spec(build(wrong))[1]))
