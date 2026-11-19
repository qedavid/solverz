"""H96: exact check of O107 (475,241,120) on C5 x C95; minus count; translates fixed by 11 (C9 group mod 95)."""
import numpy as np, itertools, math
P = r"problems/signed-difference-sets/objects/O107.txt"
L = open(P).read().split('\n'); print(L[0])
A = np.zeros((5, 95), dtype=np.int64)
for l in L[1:]:
    p = l.split()
    if p: A[int(p[0]), int(p[1])] = 1 if p[2] == '+' else -1
k = int(np.abs(A).sum()); s = int(A.sum()); minus = int((A < 0).sum())
ac = np.zeros((5, 95), dtype=np.int64)
for a in range(5):
    for b in range(95):
        ac[a, b] = int((np.roll(np.roll(A, -a, 0), -b, 1) * A).sum())
off = ac.copy(); off[0, 0] = 0
print('k', k, 's', s, 'minus', minus, 'ac0', ac[0, 0], 'off-zero values', sorted(set(off.ravel().tolist()) - {0} | ({0} if (off == 0).sum() > 1 else set())))
ok = ac[0, 0] == 241 and all(ac[a, b] == 120 for a in range(5) for b in range(95) if (a, b) != (0, 0))
print('exact SDS (475,241,120) on C5xC95:', ok)
M = sorted({pow(11, f, 95) for f in range(95)}); print('M = <11> mod 95:', M)
fix = []
for a0 in range(5):
    for b0 in range(95):
        E = np.roll(np.roll(A, -a0, 0), -b0, 1)          # E(x) = A(x + (a0,b0))
        if all(E[(t * np.arange(5)[:, None]) % 5, (t * np.arange(95)[None, :]) % 95].tolist() == E.tolist() for t in M): fix.append((a0, b0))
print('translates fixed by all of M:', fix)
mz = [tuple(int(x) for x in np.argwhere(A < 0)[0])]; print('minus at', mz)
