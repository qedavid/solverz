"""T-A5 rows: is the LP relaxation of the rigid spectral program (own formulation, exact integer data from sct) already
infeasible?  If so, find Farkas multipliers by an auxiliary LP and verify them in exact rational arithmetic.
Model: z[c,i] (class c, value i), yp[x], ym[x] in [0,1]; per x: sum T z - v yp + v ym = -s; per class sum z = 1;
sum yp = p, sum ym = q; yp + ym <= 1; translation: unit-vector classes keep only value index 0 (and its negative, w odd)."""
import sys, math, itertools, numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, identity
import sct
def build(dims, k, lam):
    G = sct.Group(dims); v = G.v; n = k - lam; rn = math.isqrt(n); s = math.isqrt(k + lam * (v - 1))
    P = sct.points(dims); cls = sct.classes_new(G, [1] * G.r, list(dims))
    cols = []; owner = []; fixed = []
    for ci, (a, w) in enumerate(cls):
        L = sct.rigid_list(w, rn); M = sct.contrib(G, a, w, P, L)
        unit = sum(1 for t in a if t) == 1 and max(a) == 1
        for i in range(len(L)):
            if unit and L[i][0] == 0: fixed.append(len(cols))      # keep only +-rn*zeta^0
            cols.append(M[i]); owner.append(ci)
    T = np.array(cols).T; nz = T.shape[1]; nc = len(cls); p = (k + s) // 2; q = (k - s) // 2
    Aeq = vstack([hstack([csr_matrix(T), -v * identity(v), v * identity(v)]),
                  hstack([csr_matrix((np.ones(nz), (owner, range(nz))), shape=(nc, nz)), csr_matrix((nc, 2 * v))]),
                  csr_matrix(np.concatenate([np.zeros(nz), np.ones(v), np.zeros(v)])[None, :]),
                  csr_matrix(np.concatenate([np.zeros(nz), np.zeros(v), np.ones(v)])[None, :])]).tocsr()
    beq = np.concatenate([-s * np.ones(v), np.ones(nc), [p], [q]])
    Aub = hstack([csr_matrix((v, nz)), identity(v), identity(v)]).tocsr(); bub = np.ones(v)
    ub = np.ones(nz + 2 * v); ub[fixed] = 0
    return Aeq, beq, Aub, bub, ub
def farkas(Aeq, beq, Aub, bub, ub):
    me, N = Aeq.shape; mu = Aub.shape[0]
    # variables: ye (me, free in [-1,1]), yu (mu, [0,1]), t (N, <= 0); maximize sum t_j ub_j - beq.ye - bub.yu
    # constraint t_j - (Aeq^T ye + Aub^T yu)_j <= 0
    A = hstack([-Aeq.T, -Aub.T, identity(N)]).tocsr()
    c = -np.concatenate([-beq, -bub, ub])
    bounds = [(-1, 1)] * me + [(0, 1)] * mu + [(None, 0)] * N
    r = linprog(c, A_ub=A, b_ub=np.zeros(N), bounds=bounds, method='highs')
    return r, me, mu
def verify(Aeq, beq, Aub, bub, ub, ye, yu, den=10**6):
    ye = [Fraction(x).limit_denominator(den) for x in ye]; yu = [max(Fraction(0), Fraction(x).limit_denominator(den)) for x in yu]
    Ae = Aeq.tocsc(); Au = Aub.tocsc(); N = Aeq.shape[1]; lhs = Fraction(0)
    for j in range(N):
        g = sum(ye[i] * int(Ae.data[t]) for t, i in zip(range(Ae.indptr[j], Ae.indptr[j + 1]), Ae.indices[Ae.indptr[j]:Ae.indptr[j + 1]]))
        g += sum(yu[i] * int(Au.data[t]) for t, i in zip(range(Au.indptr[j], Au.indptr[j + 1]), Au.indices[Au.indptr[j]:Au.indptr[j + 1]]))
        if g < 0: lhs += g * int(ub[j])
    rhs = sum(y * int(b) for y, b in zip(ye, beq)) + sum(y * int(b) for y, b in zip(yu, bub))
    return lhs > rhs, float(lhs - rhs)
if __name__ == '__main__':
    for spec in sys.argv[1:]:
        g, k, lam = spec.split(':'); dims = [int(t) for t in g.split(',')]; k = int(k); lam = int(lam)
        Aeq, beq, Aub, bub, ub = build(dims, k, lam)
        r = linprog(np.zeros(Aeq.shape[1]), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=list(zip(np.zeros(len(ub)), ub)), method='highs')
        line = f'{spec} vars={Aeq.shape[1]} LP status={r.status} ({r.message[:40]})'
        if r.status == 2:
            f, me, mu = farkas(Aeq, beq, Aub, bub, ub)
            if f.status == 0 and -f.fun > 1e-9:
                ok, gap = verify(Aeq, beq, Aub, bub, ub, f.x[:me], f.x[me:me + mu])
                line += f' farkas_opt={-f.fun:.4g} exact_certificate={ok} gap={gap:.4g}'
            else: line += f' farkas LP status={f.status} opt={-f.fun if f.status == 0 else None}'
        print(line, flush=True)
