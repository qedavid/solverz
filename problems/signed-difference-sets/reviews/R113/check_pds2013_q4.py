"""q = 4: the sets of Polhill-Davis-Smith Thm 2.2 with n = 4, f = 5, r = 1 (two empty parts) are NL_16(3);
every balanced NL_16(6) set of the claim is a disjoint union of two of them (and which such unions are PDSs)."""
import itertools, numpy as np
from rgf import fwht
from rbuild import cells
e = 2; q = 4; n = 16; order = 256
F, K, lines, classes = cells(e)
L = [lines[k] for k in sorted(lines)]; C = [classes[k] for k in sorted(classes)]
def spec(S):
    ind = np.zeros(order, dtype=np.int64); ind[sorted(S)] = 1
    W = fwht(ind); return len(S), sorted(set(W[1:].tolist()))
def thm22(zlines, perm):           # zlines: 2 lines carrying L* x 0 ; perm: classes for the other three lines in increasing order
    S = set()
    rest = [i for i in range(5) if i not in zlines]
    for i in zlines: S |= {x for x in L[i]}
    for i, c in zip(rest, perm): S |= {x | (y << 4) for x in L[i] for y in C[c]}
    return frozenset(S)
sets = {}
for zl in itertools.combinations(range(5), 2):
    for perm in itertools.permutations(range(3)):
        S = thm22(zl, perm); sets[(zl, perm)] = S
        assert spec(S) == (51, [3 - 16, 3]), spec(S)
print("Thm 2.2 shape at n = 4: %d sets, all NL_16(3) = (256, 51, 2, 12)" % len(sets))
keys = list(sets)
unions = set(); good = 0; tot = 0
for a, b in itertools.combinations(keys, 2):
    if sets[a] & sets[b]: continue
    tot += 1
    U = sets[a] | sets[b]
    if spec(U) == (102, [6 - 16, 6]):
        good += 1; unions.add(U)
print("disjoint pairs %d, of which NL_16(6): %d, distinct unions %d (the claim has 180 balanced sets at q = 4)" % (tot, good, len(unions)))
