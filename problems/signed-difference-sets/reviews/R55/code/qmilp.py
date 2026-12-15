"""O4 quotient sieve: for a coordinate quotient H = prod Z_{d_i} of G = prod Z_{m_i} (d_i | m_i), the image of an SDS has
fibre counts P_h (plus) and M_h (minus) with P_h + M_h <= |K|, sum P = (k+s)/2, sum M = (k-s)/2, and every nontrivial
character psi of H has psi(P - M) in L(ord psi, n) (exact lists, ext/xeng.py). One binary per (rational class, alpha);
|H| (P_h - M_h) = s + sum Tr(alpha zeta^-e). Translation normalised on the dual basis of H. Infeasible => no SDS."""
import sys, math, itertools, time, json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
import specmilp as sm
import xeng

def solve_quotient(shape, k, lam, d, cap=20.0):
    v = math.prod(shape); h = math.prod(d); K = v // h; n = k - lam
    s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    cls, E = sm.classes(d)
    r = len(d)
    basis = {tuple(1 if i == j else 0 for i in range(r)) for j in range(r) if d[j] > 1}
    cols = []; contrib = []; groups = []
    for a, w in cls:
        if w == 1: continue
        e = np.array([sum((ai * w // m) * xj for ai, xj, m in zip(a, x, d)) % w for x in E], dtype=np.int64)
        L = sm.alist(w, n)
        if not L: return 'none', {'why': 'empty list w=%d' % w, 'd': d}
        L = [tuple(c) for c in L]
        if a in basis:
            R = xeng.Ring.get(w); reps = []; seen = set()
            for al in L:
                if al in seen: continue
                reps.append(al)
                for t in range(w): seen.add(tuple(R.mul(list(al), list(R.pw[t]))))
            L = reps
        cw = sm.ramanujan(w)
        Tm = np.array([[cw[(i - ee) % w] for ee in range(w)] for i in range(len(L[0]))], dtype=np.int64)
        A = np.array(L, dtype=np.int64) @ Tm
        st = len(cols)
        for li, al in enumerate(L):
            cols.append(al); contrib.append(A[li][e])
        groups.append(list(range(st, len(cols))))
    ny = len(cols); nv = ny + 2 * h          # y, P (h), M (h)
    data = []; ri = []; cj = []
    for j, vec in enumerate(contrib):
        nz = np.nonzero(vec)[0]
        ri += nz.tolist(); cj += [j] * len(nz); data += (-vec[nz]).tolist()
    for x in range(h):
        ri += [x, x]; cj += [ny + x, ny + h + x]; data += [h, -h]
    Aeq = coo_matrix((data, (ri, cj)), shape=(h, nv)).tocsr()
    cons = [LinearConstraint(Aeq, s, s)]
    if groups:
        r2 = []; c2 = []
        for g, idx in enumerate(groups): r2 += [g] * len(idx); c2 += idx
        cons.append(LinearConstraint(coo_matrix(([1.0] * len(r2), (r2, c2)), shape=(len(groups), nv)).tocsr(), 1, 1))
    r3 = []; c3 = []
    for x in range(h): r3 += [x, x]; c3 += [ny + x, ny + h + x]
    cons.append(LinearConstraint(coo_matrix(([1.0] * len(r3), (r3, c3)), shape=(h, nv)).tocsr(), 0, K))
    cons.append(LinearConstraint(coo_matrix(([1.0] * h, ([0] * h, list(range(ny, ny + h)))), shape=(1, nv)).tocsr(), (k + s) // 2, (k + s) // 2))
    cons.append(LinearConstraint(coo_matrix(([1.0] * h, ([0] * h, list(range(ny + h, nv)))), shape=(1, nv)).tocsr(), (k - s) // 2, (k - s) // 2))
    ub = np.concatenate([np.ones(ny), np.full(2 * h, K)])
    t0 = time.time()
    res = milp(c=np.zeros(nv), constraints=cons, integrality=np.ones(nv), bounds=Bounds(0, ub), options={'time_limit': cap})
    info = {'d': d, 'binaries': ny, 'secs': round(time.time() - t0, 2)}
    if res.status == 2: return 'none', info
    if res.status == 0: return 'feasible', info
    return 'cut', info

def quotients(shape, hmax):
    out = []
    for d in itertools.product(*[[x for x in range(1, m + 1) if m % x == 0] for m in shape]):
        h = math.prod(d)
        if 1 < h < math.prod(shape) and h <= hmax: out.append(list(d))
    # one representative per isomorphism type is enough for a sieve only if symmetric; keep all, smallest first
    out.sort(key=lambda d: (math.prod(d), d))
    return out

def sieve(shape, k, lam, hmax=160, cap=15.0, budget=150.0, verbose=False):
    t0 = time.time(); tried = []
    seen_types = set()
    for d in quotients(shape, hmax):
        if time.time() - t0 > budget: return 'cut', tried
        try:
            vd, info = solve_quotient(shape, k, lam, d, cap)
        except AssertionError:
            return 'params', tried
        tried.append((d, vd, info.get('secs')))
        if verbose: print(d, vd, info, flush=True)
        if vd == 'none': return 'none', tried
    return 'undecided', tried

if __name__ == '__main__':
    shape = [int(x) for x in sys.argv[1].split(',')]; k = int(sys.argv[2]); lam = int(sys.argv[3])
    print(sieve(shape, k, lam, verbose=True))
