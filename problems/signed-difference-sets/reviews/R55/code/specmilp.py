"""O4 second engine: the full spectral decision as a 0/1 program (own formulation and code).
Lists: all alpha in Z[zeta_w] with alpha conj(alpha) = n from 4-ant's exact engine (ext/xeng.py, unmodified copy).
For each rational class C of characters (rep chi_a of order w) one binary per alpha in L(w, n); the class contributes
Tr(alpha * zeta_w^(-e(a,x))) to v*D(x). D(x) = p_x - q_x with binaries p, q. Translation is normalised on a basis of
the dual group (one alpha per orbit of the translation roots). s >= 0 by negation.
Verdict: 'none' only on HiGHS infeasibility; a 'set' is rebuilt and checked exactly."""
import sys, os, math, time, itertools, json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ext'))
import xeng

def mobius(n):
    r = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def phi(n):
    r = n; p = 2; m = n
    while p * p <= m:
        if m % p == 0:
            while m % p == 0: m //= p
            r = r // p * (p - 1)
        p += 1
    if m > 1: r = r // m * (m - 1)
    return r

def ramanujan(w):
    """c_w(j) = Tr_{Q(zeta_w)/Q}(zeta_w^j) for j = 0..w-1"""
    out = []
    for j in range(w):
        g = math.gcd(w, j); d = w // g
        out.append(mobius(d) * phi(w) // phi(d))
    return out

_L = {}
def alist(w, n):
    if (w, n) not in _L:
        _L[(w, n)] = xeng.full_list(w, n)
    return _L[(w, n)]

def classes(shape):
    """rational classes of the dual: list of (rep a, order w)"""
    E = list(itertools.product(*[range(m) for m in shape]))
    seen = set(); out = []
    for a in E:
        if a in seen: continue
        w = 1
        for ai, m in zip(a, shape): w = math.lcm(w, m // math.gcd(m, ai))
        for t in range(1, w + 1):
            if math.gcd(t, w) == 1: seen.add(tuple((t * ai) % m for ai, m in zip(a, shape)))
        out.append((a, w))
    return out, E

def build_and_solve(shape, k, lam, cap=60.0, verbose=False, max_vars=400000, galois=False):
    v = math.prod(shape); n = k - lam
    s2 = n + lam * v; s = math.isqrt(s2)
    assert s * s == s2
    cls, E = classes(shape)
    r = len(shape)
    basis = set()
    for j in range(r):
        a = tuple(1 if i == j else 0 for i in range(r)); basis.add(a)
    # Galois normalisation (optional): on the basis class of largest order, one alpha per orbit of
    # alpha -> zeta^t sigma_u(alpha) (units u act on every SDS: D -> D^(u); translations then fix the other basis classes)
    jg = max(range(r), key=lambda j: shape[j]); ag = tuple(1 if i == jg else 0 for i in range(r))
    cols = []           # (class index, alpha tuple)
    contrib = []        # per column: vector over x of Tr(alpha zeta^-e)
    rows_class = []
    const = np.full(v, s, dtype=np.int64)
    info = {'classes': len(cls)}
    for ci, (a, w) in enumerate(cls):
        if w == 1: continue
        e = np.zeros(v, dtype=np.int64)
        for xi, x in enumerate(E):
            e[xi] = sum((ai * w // m) * xj for ai, xj, m in zip(a, x, shape)) % w   # m divides ai*w
        L = alist(w, n)
        if not L: return 'none', dict(info, why='empty list w=%d' % w)
        L = [tuple(c) for c in L]
        if a in basis:
            # translation by g multiplies chi_a(D) by zeta_w^(g_j): keep one alpha per orbit under mult by zeta_w
            R = xeng.Ring.get(w); reps = []; seen = set()
            us = [u for u in range(1, w + 1) if math.gcd(u, w) == 1] if (galois and a == ag) else [1]
            for al in L:
                if al in seen: continue
                reps.append(al)
                for u in us:
                    su = R.sigma(list(al), u) if u != 1 else list(al)
                    for t in range(w):          # translations give the w-th roots zeta_w^t only
                        seen.add(tuple(R.mul(su, list(R.pw[t]))))
            L = reps
        cw = ramanujan(w)
        assert cw == xeng.Ring.get(w).tr
        d = len(L[0])
        # T(alpha, e) = sum_i c_i * c_w(i - e)
        Tm = np.array([[cw[(i - ee) % w] for ee in range(w)] for i in range(d)], dtype=np.int64)  # d x w
        A = np.array(L, dtype=np.int64) @ Tm   # |L| x w
        start = len(cols)
        for li, al in enumerate(L):
            cols.append((ci, al)); contrib.append(A[li][e])
        rows_class.append(list(range(start, len(cols))))
        if len(cols) > max_vars: return 'cut', dict(info, why='too many variables %d' % len(cols))
    ny = len(cols); nv = ny + 2 * v
    info.update(binaries=ny)
    # equality rows: sum_y T y - v p + v q = -s   (v rows)
    data = []; ri = []; cj = []
    for j, vec in enumerate(contrib):
        nz = np.nonzero(vec)[0]
        ri.extend(nz.tolist()); cj.extend([j] * len(nz)); data.extend(vec[nz].tolist())
    for x in range(v):
        ri += [x, x]; cj += [ny + x, ny + v + x]; data += [-v, v]
    Aeq = coo_matrix((data, (ri, cj)), shape=(v, nv)).tocsr()
    beq = -const.astype(float)
    # one alpha per class
    ri2 = []; cj2 = []
    for c, idx in enumerate(rows_class):
        ri2 += [c] * len(idx); cj2 += idx
    Acl = coo_matrix(([1.0] * len(ri2), (ri2, cj2)), shape=(len(rows_class), nv)).tocsr()
    # p + q <= 1, sum p + q = k
    ri3 = []; cj3 = []
    for x in range(v):
        ri3 += [x, x]; cj3 += [ny + x, ny + v + x]
    Apq = coo_matrix(([1.0] * len(ri3), (ri3, cj3)), shape=(v, nv)).tocsr()
    Ak = coo_matrix(([1.0] * (2 * v), ([0] * (2 * v), list(range(ny, nv)))), shape=(1, nv)).tocsr()
    cons = [LinearConstraint(Aeq, beq, beq), LinearConstraint(Acl, 1, 1), LinearConstraint(Apq, 0, 1), LinearConstraint(Ak, k, k)]
    t0 = time.time()
    res = milp(c=np.zeros(nv), constraints=cons, integrality=np.ones(nv), bounds=Bounds(0, 1),
               options={'time_limit': cap, 'disp': verbose, 'presolve': True})
    info['secs'] = round(time.time() - t0, 2); info['status'] = int(res.status); info['msg'] = res.message[:60]
    if res.status == 2: return 'none', info
    if res.status == 0 and res.x is not None:
        xs = np.rint(res.x)
        Dv = (xs[ny:ny + v] - xs[ny + v:]).astype(np.int64)
        arr = Dv.reshape(shape)
        F = np.fft.fftn(arr.astype(float)); ac = np.rint(np.fft.ifftn(F * np.conj(F)).real).astype(np.int64).reshape(-1)
        ok = int(np.count_nonzero(arr)) == k and ac[0] == k and np.all(ac[1:] == lam)
        info['set'] = ''.join({1: '+', -1: '-', 0: '0'}[int(c)] for c in Dv)
        return ('set' if ok else 'BADSET'), info
    return 'cut', info

if __name__ == '__main__':
    shape = [int(x) for x in sys.argv[1].split(',')]; k = int(sys.argv[2]); lam = int(sys.argv[3]); cap = float(sys.argv[4])
    print(build_and_solve(shape, k, lam, cap, verbose=False))
