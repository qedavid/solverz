"""R137 cross-check of engines A and B on a nonzero count.

Engine B (tomo_mitm.py) found 880 tuples of list vectors whose line sums are integral at all 121 points (they die
only by the box |W| <= 3). Each such tuple is the set of line contractions of a unique integral W on Z11^2
(11 W(g) = sum_m Y_m(l_m g) - 141), fixed by h -> 3h, with sum 141 and |chi(W)|^2 = 279. So engine A run without the
box (w0, u, v in [-B, B] for a large B), filtered to W whose 12 line contractions are all in the 6-vector list,
must find exactly the same 880 W. Both sides are recomputed here and compared as sets.
"""
import itertools, functools
from math import isqrt
import numpy as np
print = functools.partial(print, flush=True)

p = 11
QR = {(i * i) % p for i in range(1, p)}
def leg(a):
    a %= p
    return 0 if a == 0 else (1 if a in QR else -1)
D = [(1, m) for m in range(p)] + [(0, 1)]
E = np.array([[leg(D[a][0] * D[b][1] - D[a][1] * D[b][0]) for b in range(12)] for a in range(12)], dtype=np.int64)
PTS = [(x, y) for x in range(p) for y in range(p)]
def ell(m, x, y): return (y - m * x) % p if m < p else x % p
LIST = {(6, 9, 18), (6, 18, 9), (11, 8, 18), (11, 18, 8), (26, 9, 14), (26, 14, 9)}
def key(Y): return (Y[0], Y[1], Y[2])  # value at 0, at 1 (a square), at 2 (a non-square)
def const_on_orbits(Y): return all(Y[h] == (Y[1] if h in QR else Y[2]) for h in range(1, p))

def W_of(w0, u, v):
    W = {g: 0 for g in PTS}; W[(0, 0)] = w0
    for m, (a, b) in enumerate(D):
        for r in range(1, p): W[((r * a) % p, (r * b) % p)] = u[m] if r in QR else v[m]
    return W
def lines(W):
    Ys = []
    for m in range(12):
        Y = [0] * p
        for (x, y) in PTS: Y[ell(m, x, y)] += W[(x, y)]
        Ys.append(Y)
    return Ys

# engine A without the box
n, s, Bx = 279, 141, 40
A_set, raw = set(), 0
for w0 in range(-Bx, Bx + 1):
    if (s - w0) % 5: continue
    tot = (s - w0) // 5
    tau = {}
    for S in range(-2 * Bx, 2 * Bx + 1):
        q = 4 * n - (2 * w0 - tot + 11 * S) ** 2
        if q >= 0 and q % 11 == 0 and isqrt(q // 11) ** 2 == q // 11: tau[S] = isqrt(q // 11)
    if not tau: continue
    allowed = sorted(tau)
    def rec(pref, left, rem):
        if left == 0:
            if rem == 0: yield tuple(pref)
            return
        for S in allowed:
            if min(allowed) * (left - 1) <= rem - S <= max(allowed) * (left - 1):
                yield from rec(pref + [S], left - 1, rem - S)
    cnt = 0
    for Svec in rec([], 12, tot):
        cnt += 1
        t = np.array([tau[S] for S in Svec], dtype=np.int64)
        nz = int((t != 0).sum())
        sg = np.ones((2 ** nz, 12), dtype=np.int64)
        sg[:, t != 0] = np.array(list(itertools.product((1, -1), repeat=nz)), dtype=np.int64).reshape(2 ** nz, nz)
        dd = (sg * t) @ E
        dd = dd[~(dd % 11).any(axis=1)] // 11
        Sv = np.array(Svec, dtype=np.int64)
        dd = dd[~((Sv + dd) % 2).any(axis=1)]
        for row in dd:
            u = tuple(int(a) for a in (Sv + row) // 2); v = tuple(int(a) for a in (Sv - row) // 2)
            raw += 1
            Ys = lines(W_of(w0, u, v))
            if all(const_on_orbits(Y) and key(Y) in LIST for Y in Ys):
                A_set.add((w0, u, v))
    print(f"engine A, no box: w0 = {w0}, sum S = {tot}, allowed S -> |T| = {tau}, {cnt} S-vectors")
print(f"engine A, no box: {raw} integral W in all; {len(A_set)} with every line contraction in the list")
print("  max |W| over these:", max(max(abs(w0), max(map(abs, u)), max(map(abs, v))) for (w0, u, v) in A_set) if A_set else None)

# engine B: all tuples with integral line sums, mapped to W
W6 = sorted(LIST)
vecs = [[w if h == 0 else (x if h in QR else y) for h in range(p) for (w, x, y) in [t]] for t in W6]
def contrib(m, b): return np.array([b[ell(m, x, y)] for (x, y) in PTS], dtype=np.int64)
def half(lines_):
    combos = list(itertools.product(range(6), repeat=len(lines_)))
    S = np.zeros((len(combos), len(PTS)), dtype=np.int64)
    for i, m in enumerate(lines_):
        S += np.stack([contrib(m, b) for b in vecs])[np.array([c[i] for c in combos])]
    return S
SL, SR = half(range(6)), half(range(6, 12))
table = {}
for i, row in enumerate(np.mod(SL, p).astype(np.uint8)): table.setdefault(row.tobytes(), []).append(i)
B_set = set()
for j, row in enumerate(np.mod(s - SR, p).astype(np.uint8)):
    for i in table.get(row.tobytes(), []):
        Wv = (SL[i] + SR[j] - s) // p
        W = {g: int(Wv[k]) for k, g in enumerate(PTS)}
        u = tuple(W[(D[m][0] % p, D[m][1] % p)] for m in range(12))
        v = tuple(W[((2 * D[m][0]) % p, (2 * D[m][1]) % p)] for m in range(12))
        assert W == W_of(W[(0, 0)], u, v)
        B_set.add((W[(0, 0)], u, v))
print(f"engine B: {len(B_set)} distinct W from the integral tuples")
print("engine A set == engine B set:", A_set == B_set)
print("W(0) histogram:", {w: sum(1 for x in B_set if x[0] == w) for w in sorted({x[0] for x in B_set})})
