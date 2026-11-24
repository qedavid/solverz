"""Case (a) for N7390, N7410 by lifting: a t-fixed D on Z2 x Z8 x Z11 contracts to a t-fixed W on Z8 x Z11 (quotient by the Z2
factor). For each W in that list (a1_engine), lift cell by cell: D(0, y, cell) + D(1, y, cell) = W(y, cell), D values in
{-1, 0, 1}; DFS over the 8 x 3 cells with the exact row-weight budget sum D^2 = k (orbit sizes 1, 5, 5), then D's full
autocorrelation on G is checked in integers."""
import sys, math, itertools
import numpy as np
import a1_engine as E
Qs, Ns = E.Qs, E.Ns
def ws_list(Ub, B, n, lam, v):
    els, add, _ = E.group(Ub); N = len(els); s = math.isqrt(n + lam * v); out = []
    for A in E.list_A(N, add, s, B, n, lam * B, True):
        cands = [[(w0, (int(a) - w0) // 5) for w0 in range(-B, B + 1) if (int(a) - w0) % 5 == 0 and abs((int(a) - w0) // 5) <= 2 * B] for a in A]
        for dec in itertools.product(*cands):
            w0 = np.array([c[0] for c in dec]); sig = np.array([c[1] for c in dec]); R = 2 * w0 - sig
            T = -E.acorr(R, R, add); T[0] += 4 * n
            if np.any(T % 11) or T[0] < 0: continue
            for d in E.list_delta(N, add, R, sig, B, T // 11): out.append((w0, (sig + d) // 2, (sig - d) // 2))
    return out
def run(name, v, k, lam):
    n = k - lam; Ws = ws_list((8,), 2, n, lam, v); sz = [1, 5, 5]; found = 0; leaves = 0
    for w0, wq, wn in Ws:
        cells = [(y, c, int((w0, wq, wn)[c][y])) for y in range(8) for c in range(3)]
        cur = {}
        def opts(w): return [(a, w - a) for a in (-1, 0, 1) if -1 <= w - a <= 1]
        minc = [min(sz[c] * (a * a + b * b) for a, b in opts(w)) for (y, c, w) in cells]
        suf = [0] * (len(cells) + 1)
        for i in range(len(cells) - 1, -1, -1): suf[i] = suf[i + 1] + minc[i]
        def rec(i, budget):
            nonlocal found, leaves
            if budget < suf[i]: return
            if i == len(cells):
                if budget: return
                leaves += 1
                D = np.zeros((2, 8, 11), dtype=np.int64)
                for (y, c, w), (a, b) in zip(cells, [cur[j] for j in range(len(cells))]):
                    xs = [0] if c == 0 else (Qs if c == 1 else Ns)
                    D[0, y, xs] = a; D[1, y, xs] = b
                ok = True
                for g in itertools.product(range(2), range(8), range(11)):
                    if g == (0, 0, 0): continue
                    if int((D * np.roll(D, (-g[0], -g[1], -g[2]), axis=(0, 1, 2))).sum()) != lam: ok = False; break
                found += ok
                return
            y, c, w = cells[i]
            for a, b in opts(w):
                cost = sz[c] * (a * a + b * b)
                if cost <= budget: cur[i] = (a, b); rec(i + 1, budget - cost)
        rec(0, k)
    print(name, 'W on Z8 x Z11:', len(Ws), '; lifts with the right weight:', leaves, '; t-fixed D on G:', found, flush=True)
run('N7390', 176, 106, 6); run('N7410', 176, 116, 16)
