"""Single building-set piece: A on N with values in {0,±1}, sum sigma, chi(A) = ±9 zeta^j on every class in `own`,
chi(A) = 0 on every other nontrivial class.  The class data of the owned classes are the only freedom:
  81*A(x) = sigma + 9 * sum_{C in own} eps_C c_o(j_C - <c_C, x>).
solve_piece(N, own, sigma, ...) -> A or None (status)."""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
from fmilp import classes, ram


def solve_piece(N, cls, own, sigma, time_limit=60, nominus=False, fix_first=True, seed=0):
    v = N.v
    T = N.pairing()
    cols = []
    for ci in own:
        a, o = cls[ci]
        t = (T[a] // (N.E // o)) % o
        R = np.array([ram(x, o, 3) for x in range(o)])
        for eps in (1, -1):
            for j in range(o):
                if fix_first and ci == own[0] and j != 0:
                    continue
                cols.append((ci, eps, j, eps * 9 * R[(j - t) % o]))
    nz = len(cols)
    nvar = nz + 2 * v
    A = lil_matrix((len(own) + 2 * v, nvar))
    lo, hi = [], []
    r = 0
    for ci in own:
        for idx, c in enumerate(cols):
            if c[0] == ci:
                A[r, idx] = 1
        lo.append(1); hi.append(1); r += 1
    for x in range(v):
        for idx, c in enumerate(cols):
            if c[3][x] != 0:
                A[r, idx] = -c[3][x]
        A[r, nz + x] = v
        A[r, nz + v + x] = -v
        lo.append(sigma); hi.append(sigma); r += 1
    for x in range(v):
        A[r, nz + x] = 1; A[r, nz + v + x] = 1
        lo.append(0); hi.append(1); r += 1
    lb = np.zeros(nvar); ub = np.ones(nvar)
    if nominus:
        ub[nz + v:] = 0
    obj = np.zeros(nvar)
    if seed:
        obj[:nz] = np.random.default_rng(seed).normal(size=nz)
    res = milp(obj, constraints=[LinearConstraint(csr_matrix(A[:r]), lo, hi)],
               integrality=np.ones(nvar), bounds=Bounds(lb, ub), options=dict(time_limit=time_limit, disp=False))
    if res.x is None:
        return None, res.status
    xx = np.round(res.x).astype(int)
    return xx[nz:nz + v] - xx[nz + v:], res.status
