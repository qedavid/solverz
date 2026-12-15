"""Rule U on stored objects (exploration): for rigid rows with m odd, per fibre c of G = U x V compute z_c, N_c (# nontrivial
chi of U with f_c^(chi) != 0, numerically) and the F_2-rank of the translates of 1_{Z_c}; check rank = N_c + [z_c odd]
(C1) and z_c * rank >= |U| (C2)."""
import os, re, math, itertools
import numpy as np
from ruleu_indep import fac, sc
from objcheck import load, OBJ
def f2rank(M):
    M = M.copy() % 2; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c]: M[i] ^= M[r]
        r += 1
    return r
tot = bad = 0
for fn in sorted(os.listdir(OBJ), key=lambda s: (len(s), s)):
    if not fn.startswith('O'): continue
    r = load(os.path.join(OBJ, fn))
    if r is None: continue
    shape, D, v, k, lam = r
    n = k - lam; m = math.isqrt(max(n, 0))
    if n <= 1 or m * m != n or m % 2 == 0: continue
    P = list(fac(m))
    if any(v % p for p in P) or not all(sc(p, math.lcm(*shape)) for p in P): continue
    # split each axis into its P-part and P'-part via CRT
    Uax, Vax = [], []
    for g in shape:
        pu = math.prod(p ** e for p, e in fac(g).items() if p in P); Uax.append(pu); Vax.append(g // pu)
    Ushape = tuple(Uax); Vshape = tuple(Vax)
    Upts = list(itertools.product(*[range(q) for q in Ushape])); Vpts = list(itertools.product(*[range(q) for q in Vshape]))
    def crt(uu, vv):
        out = []
        for a, b, pu, pv in zip(uu, vv, Ushape, Vshape):
            g = pu * pv
            x = next(x for x in range(g) if x % pu == a and x % pv == b)
            out.append(x)
        return tuple(out)
    Us = len(Upts)
    # translate matrix index
    idx = {u: i for i, u in enumerate(Upts)}
    addU = lambda a, b: tuple((x + y) % q for x, y, q in zip(a, b, Ushape))
    chars = Upts[1:]
    E = np.array([[np.exp(2j * np.pi * sum(ci * ui / q for ci, ui, q in zip(c, u, Ushape))) for u in Upts] for c in chars])
    for vv in Vpts:
        f = np.array([D[crt(u, vv)] for u in Upts])
        z = int((f == 0).sum())
        N = int((np.abs(E @ f) > 1e-6).sum())
        M = np.zeros((Us, Us), dtype=np.uint8)
        Z = [u for u, x in zip(Upts, f) if x == 0]
        for i, t in enumerate(Upts):
            for zz in Z: M[i, idx[addU(t, zz)]] = 1
        rk = f2rank(M)
        ok1 = rk == N + (z % 2); ok2 = (z == 0 and N == 0) or (z > 0 and z * rk >= Us)
        tot += 1; bad += not (ok1 and ok2)
        if not (ok1 and ok2): print('FAIL', fn, vv, z, N, rk)
    print(fn, shape, (v, k, lam), 'm', m, '|U|', Us, 'fibres', len(Vpts), 'checked')
print('fibres', tot, 'failures', bad)
