"""Positive control for a1.py's X0 machinery: O447 = SDS(273, 84, 3) on Z_273 = Z_3 x Z_91.
X0 = A0 - A1 on H = Z_91 must have entries 0,+-1,+-2, X0 X0^(-1) = 81, and a translate fixed by 3;
then the orbit vector of that translate must pass a1's autocorrelation tensor test."""
import re, numpy as np
from common import Grp, PROB, mgroup, factor
lines = open(PROB / "objects" / "O447.txt", encoding="utf-8").read().split("\n")
D = np.zeros(273, dtype=int)
for ln in lines[1:]:
    p = ln.split()
    if len(p) == 2 and p[1] in "+-":
        D[int(p[0])] = 1 if p[1] == "+" else -1
# CRT: x in Z_273 <-> (x mod 3, x mod 91); alpha generates the Z_3 part
best = None
for shift in range(273):
    Ds = np.roll(D, -shift)            # Ds[x] = D[x + shift]
    A = np.zeros((3, 91), dtype=int)
    for x in range(273):
        A[x % 3, x % 91] = Ds[x]
    if not (np.array_equal(A[1], A[2])):
        continue
    X0 = A[0] - A[1]
    ac = np.array([int(np.dot(X0, np.roll(X0, -g))) for g in range(91)])
    if ac[0] == 81 and np.all(ac[1:] == 0):
        best = (shift, X0); break
print("found coset decomposition:", best is not None)
shift, X0 = best
print("X0 values:", sorted(set(X0.tolist())), "sum", X0.sum(), "#2s", int(np.sum(np.abs(X0) == 2)))
H = Grp([91]); MH = mgroup(list(factor(81)), 91)
orbs = H.orbits(MH)
fixed = None
for c in range(91):
    Y = np.roll(X0, -c)
    if all(len({int(Y[x]) for x in o}) == 1 for o in orbs):
        fixed = Y; break
print("translate fixed by <3>:", fixed is not None, "orbits", len(orbs))
lab = [0] * 91
for i, o in enumerate(orbs):
    for x in o:
        lab[x] = i
V = np.array([int(fixed[o[0]]) for o in orbs])
reps = [o[0] for o in orbs if 0 not in o]
C = np.zeros((len(reps), len(orbs), len(orbs)), dtype=np.int64)
for r, g in enumerate(reps):
    for x in range(91):
        C[r, lab[x], lab[(x + g) % 91]] += 1
print("tensor autocorrelation zero:", bool(np.all(np.einsum('i,rij,j->r', V, C, V) == 0)),
      "sum sq", int(sum(len(o) * V[i] ** 2 for i, o in enumerate(orbs))))
