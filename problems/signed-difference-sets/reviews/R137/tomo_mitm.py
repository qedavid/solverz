"""R137 engine B: line tomography for N36257 by meet-in-the-middle, no certificate, no symmetry break.

Z11^2 has 12 lines through 0; line m is the kernel of l_m(x, y) = y - m x (m < 11) or l_11(x, y) = x.
For W the contraction of D onto Z11^2 (|W| <= 3) and Y_m its contraction along l_m:
sum_m Y_m(l_m(g)) = 11 W(g) + s at every g. Each Y_m lies in the list of lists.py. Search all 6^12 tuples:
left half (lines 0..5) and right half (6..11) joined on the residues mod 11 at all 121 points, then the box.
Positive control: a planted W, each line also allowed its own contraction of W; the tuple must be found.
"""
import itertools, random, sys
import numpy as np

p = 11
PTS = [(x, y) for x in range(p) for y in range(p)]
def ell(m, x, y):
    return (y - m * x) % p if m < p else x % p

def contrib(m, b):
    return np.array([b[ell(m, x, y)] for (x, y) in PTS], dtype=np.int32)

def half(lines, lists):
    vecs = [[contrib(m, b) for b in lists[m]] for m in lines]
    combos = list(itertools.product(*[range(len(lists[m])) for m in lines]))
    S = np.zeros((len(combos), len(PTS)), dtype=np.int32)
    for i, m in enumerate(lines):
        idx = np.array([c[i] for c in combos])
        S += np.stack(vecs[i])[idx]
    return combos, S

def search(lists, s, c):
    L, R = list(range(6)), list(range(6, 12))
    cl, SL = half(L, lists)
    cr, SR = half(R, lists)
    table = {}
    for i, row in enumerate(np.mod(SL, p).astype(np.uint8)):
        table.setdefault(row.tobytes(), []).append(i)
    need = np.mod(s - SR, p).astype(np.uint8)
    integral, boxed, found = 0, 0, []
    for j, row in enumerate(need):
        hit = table.get(row.tobytes())
        if not hit: continue
        T = SL[hit] + SR[j]
        z = (T - s) // p
        assert np.all((T - s) % p == 0)
        integral += len(hit)
        ok = np.all(np.abs(z) <= c, axis=1)
        for i in np.nonzero(ok)[0]:
            boxed += 1
            found.append(tuple(cl[hit[i]]) + tuple(cr[j]))
    return integral, boxed, found

W6 = [
    [6, 9, 18, 9, 9, 9, 18, 18, 18, 9, 18], [6, 18, 9, 18, 18, 18, 9, 9, 9, 18, 9],
    [11, 8, 18, 8, 8, 8, 18, 18, 18, 8, 18], [11, 18, 8, 18, 18, 18, 8, 8, 8, 18, 8],
    [26, 9, 14, 9, 9, 9, 14, 14, 14, 9, 14], [26, 14, 9, 14, 14, 14, 9, 9, 9, 14, 9]]

# positive controls: planted W (random, |W| <= 3), twice
rng = random.Random(137)
for trial in range(2):
    Wp = {g: rng.randint(-3, 3) for g in PTS}
    sW = sum(Wp.values())
    Ys = []
    for m in range(12):
        Y = [0] * p
        for (x, y) in PTS: Y[ell(m, x, y)] += Wp[(x, y)]
        Ys.append(Y)
    lists = [W6 + [Ys[m]] for m in range(12)]
    integral, boxed, found = search(lists, sW, 3)
    planted = tuple([6] * 12)
    print(f"control {trial}: s_W = {sW}, integral tuples {integral}, in box {boxed}, planted found: {planted in found}")

integral, boxed, found = search([W6] * 12, 141, 3)
print(f"N36257: 6^12 = {6**12} tuples; integral at all 121 points: {integral}; also |z| <= 3: {boxed}")
print("verdict:", "KILLED" if boxed == 0 else f"NOT KILLED {found[:5]}")
