"""Numeric check of the two intermediate character sums of the hand proof, e = 1..5, own arithmetic."""
import numpy as np
from rgf import fwht
from rbuild import cells

for e in (1, 2, 3, 4, 5):
    q = 1 << e
    F, K, lines, classes = cells(e)
    L = [lines[k] for k in sorted(lines)]
    T = []
    for li in L:
        ind = np.zeros(F.size, dtype=np.int64); ind[li] = 1
        T.append(fwht(ind))
    T = np.array(T)                      # lines x characters of GF(q^2)
    ok_vals = set(T[:, 1:].flatten().tolist()) == ({q - 1, -1} if q > 1 else set())
    one_dual = bool(np.all((T[:, 1:] == q - 1).sum(axis=0) == 1))
    per_line = sorted(set((T[:, 1:] == q - 1).sum(axis=1).tolist()))
    print("e=%d: line sums off 0 take values %s (want {-1, q-1} = {-1, %d}): %s; every nontrivial character is q-1 on exactly one line: %s; "
          "characters per dual line: %s (want [%d]); trivial character: %s"
          % (e, sorted(set(T[:, 1:].flatten().tolist())), q - 1, ok_vals, one_dual, per_line, q - 1, sorted(set(T[:, 0].tolist()))))
C = [classes[k] for k in sorted(classes)]
T = []
for cj in C:
    ind = np.zeros(16, dtype=np.int64); ind[cj] = 1
    T.append(fwht(ind))
T = np.array(T)
print("GF(16) classes x characters (rows = classes, column 0 trivial):")
print(T)
print("each nontrivial character is -3 on exactly one class and +1 on the others:", bool(np.all((T[:, 1:] == -3).sum(axis=0) == 1) and set(T[:, 1:].flatten().tolist()) == {1, -3}))
