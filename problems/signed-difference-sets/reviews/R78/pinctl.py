"""Partial control: N19854's W restricted to the 9 largest M-orbits pinned; wcheck's DFS logic searches the rest."""
import numpy as np, math
import wcheck
from twist import load, OBJ
Vf, v, k, lam, D = load(OBJ + 'O447.txt')
S = np.zeros((3, 91), dtype=int)
for x in range(273): S[x % 3, x % 91] = D[x]
W = S[1] - S[0]
M = sorted({pow(3, j, 91) for j in range(12)})
els, orbs = wcheck.orbits([91], M)
orbs.sort(key=len, reverse=True)
pinned = {i: int(W[orbs[i][0][0]]) for i in range(9)}
R = len(orbs); sz = [len(o) for o in orbs]; n = 81; r = 9
sols = []
def exact(vals):
    Wv = np.zeros(91, dtype=np.int64)
    for o, c in zip(orbs, vals):
        for x in o: Wv[x[0]] = c
    return all(int((Wv * np.roll(Wv, -d)).sum()) == (n if d == 0 else 0) for d in range(91))
vals = [0] * R
def rec(i, sq, sm):
    if i == R:
        if sq == n and sm == r and exact(vals): sols.append(list(vals))
        return
    for c in ([pinned[i]] if i in pinned else (-2, -1, 0, 1, 2)):
        q = sq + sz[i] * c * c
        if q > n: continue
        vals[i] = c; rec(i + 1, q, sm + sz[i] * c)
    vals[i] = 0
rec(0, 0, 0)
truth = [int(W[o[0][0]]) for o in orbs]
print('orbits', R, 'pinned 9; completions found', len(sols), 'set W among them:', truth in sols)
