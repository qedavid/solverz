"""Angle 2 recompute (independent engine a1_engine): W on G/U[2] (box 4) with its constant-parity count, and for U = Z4 x Z4 the
list of admissible A on U for a t-fixed D (box 1, A = 0, +-1 mod 5), each followed by the delta search."""
import sys, math, itertools, time
import numpy as np
import a1_engine as E
name, v, k, lam = sys.argv[1], *map(int, sys.argv[2:5]); Ub2 = tuple(map(int, sys.argv[5].split(','))); U = tuple(map(int, sys.argv[6].split(',')))
n = k - lam; t0 = time.time()
nA, ns, npar = E.solve(Ub2, 4, n, lam, v)
print(name, 'G/U[2]: Ubar', Ub2, 'A', nA, 'W', ns, 'constant parity', npar, f'{time.time() - t0:.0f}s', flush=True)
if len(sys.argv) > 7:
    els, add, _ = E.group(U); s = math.isqrt(n + lam * v)
    As = E.list_A(len(els), add, s, 1, n, lam, True); sols = 0
    for A in As:
        cands = [[(w0, (int(a) - w0) // 5) for w0 in range(-1, 2) if (int(a) - w0) % 5 == 0 and abs((int(a) - w0) // 5) <= 2] for a in A]
        for dec in itertools.product(*cands):
            w0 = np.array([c[0] for c in dec]); sig = np.array([c[1] for c in dec]); R = 2 * w0 - sig
            T = -E.acorr(R, R, add); T[0] += 4 * n
            if np.any(T % 11) or T[0] < 0: continue
            sols += len(E.list_delta(len(els), add, R, sig, 1, T // 11))
    print(name, 'case (a) on U', U, 'admissible A', len(As), 't-fixed D', sols, f'{time.time() - t0:.0f}s', flush=True)
