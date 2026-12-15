"""Variant: G1 of order 16 with G1 - 0 partitioned into three (16,5,0,2) PDSs, times GF(q^2) with its spread.
Own code. All abelian groups of order 16; for each partition (all of them), e = 1..4, random balanced choices;
direct difference counting in G1 x Z_2^(2e); then the signed set P - [0] on every shift."""
import itertools, random, sys, numpy as np
from rbuild import cells, random_balanced

rng = random.Random(4)
GROUPS = {"Z2^4": (2, 2, 2, 2), "Z4xZ2^2": (4, 2, 2), "Z4^2": (4, 4), "Z8xZ2": (8, 2), "Z16": (16,)}
for name, mods in GROUPS.items():
    els = list(itertools.product(*[range(m) for m in mods]))
    ix = {p: t for t, p in enumerate(els)}
    add = np.array([[ix[tuple((a + b) % m for a, b, m in zip(p, r_, mods))] for r_ in els] for p in els])
    neg = np.array([ix[tuple((-a) % m for a, m in zip(p, mods))] for p in els])
    zero = ix[tuple(0 for _ in mods)]
    def is_clebsch(D):
        Ds = set(D)
        if zero in Ds or any(int(neg[d]) not in Ds for d in D):
            return False
        for g in range(16):
            if g == zero:
                continue
            c = sum(1 for d in D if int(add[g][neg[d]]) in Ds)       # number of d with g - d in D
            if c != (0 if g in Ds else 2):
                return False
        return True
    nz = [t for t in range(16) if t != zero]
    pds = [frozenset(D) for D in itertools.combinations(nz, 5) if is_clebsch(D)]
    parts = [(A, B, C) for A, B, C in itertools.combinations(pds, 3) if not (A & B or A & C or B & C)]
    print("%s: (16,5,0,2) PDSs %d, partitions of G - 0 into three %d" % (name, len(pds), len(parts))); sys.stdout.flush()
    if not parts:
        continue
    for e in (1, 2, 3, 4):
        q = 1 << e; n = 4 * q; r = n // 2 - 2; Q2 = q * q; order = 16 * Q2
        F, K, lines, _ = cells(e)
        L = [lines[k] for k in sorted(lines)]
        want = (r * (n + 1), r * r + 3 * r - n, r * r + r)
        use = parts if e <= 3 else parts[:3]
        allok = True; sds_ok = True; ntests = 0
        for part in use:
            first, second = random_balanced(e, rng)
            S = []
            for i, c in first.items():
                ys = [zero] + sorted(part[c])
                S += [(y, x) for x in L[i] for y in ys]
            for i, o in second.items():
                ys = [y for j in range(3) if j != o for y in sorted(part[j])]
                S += [(y, x) for x in L[i] for y in ys]
            Sy = np.array([s[0] for s in S]); Sx = np.array([s[1] for s in S])
            ind = np.zeros((16, Q2), dtype=np.int64); ind[Sy, Sx] = 1
            assert ind[zero, 0] == 0 and np.array_equal(ind, ind[neg, :][np.argsort(np.arange(16))])  # symmetric: ind[-y, x] = ind[y, x]
            lam, mu = set(), set()
            for gy in range(16):
                for gx in range(Q2):
                    if gy == zero and gx == 0:
                        continue
                    c = int(ind[add[Sy, gy], Sx ^ gx].sum())
                    (lam if ind[gy, gx] else mu).add(c)
            ok = (len(S) == want[0] and lam == {want[1]} and mu == {want[2]})
            allok = allok and ok
            # signed set: +1 on P = G - 0 - S, -1 at 0
            D = 1 - ind; D[zero, 0] = -1
            Py, Px = np.nonzero(D != 0)
            vals = set()
            for gy in range(16):
                for gx in range(Q2):
                    if gy == zero and gx == 0:
                        continue
                    vals.add(int((D[Py, Px] * D[add[Py, gy], Px ^ gx]).sum()))
            sds_ok = sds_ok and (vals == {(n // 2 + 1) * (n // 2 + 2)}) and (len(Py) == (n + 1) * (n // 2 + 1) + 1)
            ntests += 1
        print("   e=%d: %s x Z_2^%d, %d partitions tested, NL_%d(%d) = (%d, %d, %d, %d) for all: %s; signed set (%d, %d, %d) on every shift for all: %s"
              % (e, name, 2 * e, ntests, n, r, order, want[0], want[1], want[2], allok, order, (n + 1) * (n // 2 + 1) + 1, (n // 2 + 1) * (n // 2 + 2), sds_ok)); sys.stdout.flush()
