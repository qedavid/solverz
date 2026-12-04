"""pds_e4c4 with the odd/even split: for G = C2^4 x C4, A = P n Omega is fixed by its odd part D(e) = 1_A(e) - 1_A(e+z)
(the 16 characters with psi(z) = -1) and its even part Abar(e) = 1_A(e) + 1_A(e+z) (the 16 characters trivial on z).
Usage: k r s (eigenvalues r > s). Counts (A, B_E) pairs."""
import itertools, sys
from collections import Counter
import numpy as np
K, R, S = (int(x) for x in sys.argv[1:4])
E = list(itertools.product(range(2), repeat=4))
H = np.array([[(-1) ** (sum(x * y for x, y in zip(a, b)) % 2) for b in E] for a in E])   # H[a][e]
def all_vecs(choices):  # rows = every combination
    return np.array(list(itertools.product(*choices)), dtype=np.int64)
odd = all_vecs([(R, S)] * 16) @ H          # 16 * D(e)
ok = np.all(np.isin(odd, (-16, 0, 16)), axis=1)
odd = odd[ok] // 16
oddkey = Counter()
for D in odd:
    if D[0] == 1: continue                  # D(0) = -1_A(z) <= 0
    oddkey[(tuple(D != 0), int(D[0]))] += 1
total, nB = 0, 0
for size in range(0, K // 2 + 1):
    if K - 4 * size not in (R, S): continue
    for BE in itertools.combinations(range(16), size):
        v = H[:, list(BE)].sum(axis=1)
        if not np.all(np.isin(v[1:], (0, (R - S) // 4, -(R - S) // 4))): continue
        nB += 1
        ch = [(K - 2 * size,)] + [((R + S) // 2,) if v[a] != 0 else (R, S) for a in range(1, 16)]
        ev = all_vecs(ch) @ H               # 16 * Abar(e)
        good = np.all(np.isin(ev, (0, 16, 32)), axis=1)
        for Ab in ev[good] // 16:
            if Ab[0] == 2: continue
            total += oddkey.get((tuple(Ab == 1), -int(Ab[0])), 0)
print(K, R, S, "C2^4 x C4 split: admissible B_E", nB, "; (A, B_E) solutions", total)
