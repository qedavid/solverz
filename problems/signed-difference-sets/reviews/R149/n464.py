"""R145: Example n464, recomputed: no signed difference sets Z (27,14,5) and T (27,9,0) in K = Z3 x Z9 with
disjoint supports (then D = (1+[h])Z + (1-[h])T is excluded, Theorem halving (b)).

Z has coefficient sum +-12 (s^2 = 14 + 5*26 = 144): after a sign, 13 plus points and 1 minus point; translate the
minus point to 0.  All such Z are enumerated (the C(26,13) supports, as bit masks), then every T on the 13 zeros
of Z: 9 points, coefficient sum +-3 (s^2 = 9), so 3 or 6 minus points.  T need not be normalised (Z fixes the
translate), and -T is covered by taking both 3 and 6 minus points.
Usage: python n464.py
"""
import itertools
import numpy as np

A, B = 3, 9
V = A * B
pos = lambda i, j: 9 * (i % A) + (j % B)
ROT = np.zeros((B, 512), dtype=np.uint32)          # ROT[b][w]: the 9-bit word w with bit j moved to j + b
for b in range(B):
    for w in range(512):
        r = 0
        for j in range(B):
            if w >> j & 1:
                r |= 1 << ((j + b) % B)
        ROT[b][w] = r
POP = np.array([bin(w).count("1") for w in range(512)], dtype=np.uint8)


def shift(m, a, b):
    """mask of S + (a, b)."""
    out = np.zeros_like(m)
    for i in range(A):
        blk = (m >> np.uint32(9 * i)) & np.uint32(511)
        out |= ROT[b][blk] << np.uint32(9 * ((i + a) % A))
    return out


def pop(m):
    return POP[m & np.uint32(511)].astype(np.int16) + POP[(m >> np.uint32(9)) & np.uint32(511)] + POP[(m >> np.uint32(18)) & np.uint32(511)]


gs = [(a, b) for a in range(A) for b in range(B) if (a, b) != (0, 0)]
sols = []
tried = 0
CH = 1 << 22
for start in range(0, 1 << 26, CH):
    m = (np.arange(start, start + CH, dtype=np.uint32) << np.uint32(1))     # bit 0 (the point 0) is not in S
    m = m[pop(m) == 13]
    tried += len(m)
    for (a, b) in gs:
        if len(m) == 0:
            break
        g = pos(a, b)
        gn = pos(-a, -b)
        c = pop(m & shift(m, a, b)) - ((m >> np.uint32(g)) & np.uint32(1)).astype(np.int16) - ((m >> np.uint32(gn)) & np.uint32(1)).astype(np.int16)
        m = m[c == 5]
    sols.extend(int(x) for x in m)
print("supports tried:", tried, "(C(26,13) = 10400600); signed sets Z (27,14,5) with the minus point at 0:", len(sols), flush=True)

perm = [[pos(x // 9 + a, x % 9 + b) for x in range(V)] for (a, b) in [(0, 0)] + gs]


def autocorr_rows(T):
    return np.stack([(T * T[:, p]).sum(axis=1) for p in perm], axis=1)


pairs = 0
nT = 0
tsets = 0
for zm in sols:
    Z = np.array([1 if zm >> x & 1 else 0 for x in range(V)], dtype=np.int16)
    Z[0] = -1
    assert (autocorr_rows(Z[None, :])[0] == np.array([14] + [5] * 26)).all()
    zeros = [x for x in range(V) if Z[x] == 0]
    assert len(zeros) == 13
    rows = []
    for supp in itertools.combinations(zeros, 9):
        for nminus in (3, 6):
            for minus in itertools.combinations(supp, nminus):
                t = np.zeros(V, dtype=np.int16)
                t[list(supp)] = 1
                t[list(minus)] = -1
                rows.append(t)
    T = np.array(rows)
    nT += len(T)
    ac = autocorr_rows(T)
    good = (ac[:, 1:] == 0).all(axis=1)
    pairs += int(good.sum())
print("candidates T tried:", nT, "; pairs (Z, T) with disjoint supports:", pairs, flush=True)

# how many (27,9,0) sets T exist at all on Z3 x Z9 with T(0) != 0 fixed?  not needed; but check that the Z exist
# and that some T exists somewhere (so that the example is not vacuous): T from a random search is skipped.
print("example of Z (mask):", sols[:1])
