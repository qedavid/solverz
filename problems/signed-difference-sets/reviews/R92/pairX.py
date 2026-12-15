# Independent exact enumeration of X in O[F], F = Z_3^a, O = Z[eta], eta = (-1 + sqrt(-r))/2, with X X* = p
# (every character value of norm p), from the Fourier side; no two-kinds lemma used.
# Element of K = Q(w, sqrt(-r)) as (a, c, b, d) meaning (a + c*eta) + (b + d*eta)*w.
# X = A + B*eta = (D0 - D2) + (D1 - D2)*eta, so v = B, z = 2A - B; the SDS box is A, B, A - B in [-2, 2].
# Normalisation: translations of F make the unit of psi(X) on each basis line have w-exponent 0.
import itertools, math, sys
import numpy as np
sys.path.insert(0, '.')
from flat3 import setup, canon
def sub(x, y): return tuple(a - b for a, b in zip(x, y))
def add(x, y): return tuple(a + b for a, b in zip(x, y))
def winv(x):  # times w^2 = w^-1: (u + v w) w^2 = (v - u) - u w
    a, c, b, d = x; return (b - a, d - c, -a, -c)
def sig3(x):  # w -> conj w: (u + v w) -> (u - v) - v w
    a, c, b, d = x; return (a - b, c - d, -b, -d)
def elements(p, r):
    B = int(2 * math.isqrt(p) + 3); R = np.arange(-B, B + 1)
    a, c, b, d = np.meshgrid(R, R, R, R, indexing='ij')
    out = []
    for wv in (np.exp(2j * np.pi / 3), np.exp(-2j * np.pi / 3)):
        eta = (-1 + 1j * math.sqrt(r)) / 2
        z = (a + c * eta) + (b + d * eta) * wv
        out.append(np.abs(np.abs(z) ** 2 - p) < 1e-6)
    m = out[0] & out[1]
    return [tuple(int(t) for t in (a[i], c[i], b[i], d[i])) for i in zip(*np.nonzero(m))]
def run(rk, r, p, y_rule, limit=None, collect=None):
    els = elements(p, r)
    triv = [e for e in els if e[2] == 0 and e[3] == 0]
    order, closes = setup(rk)
    basis = [tuple(1 if i == j else 0 for i in range(rk)) for j in range(rk)]
    def is_w0unit(e):  # e = +-alpha with alpha in a fixed set? we keep e if e*w^j for j=1,2 is 'later' in a total order
        orb = [e, winv(winv(e)), winv(e)]  # e, e*w, e*w^2
        return e == min(orb)
    sols = []; stats = {'count': 0, 'v_point': 0, 'box': 0}
    for X0 in triv:
        # options per line: value x on psi, sigma3(x) on -psi; line quotient integrality with X0
        def line_ok(x):
            xs = [x, winv(x), winv(winv(x))]; xb = sig3(x); xbs = [xb, winv(winv(xb)), winv(xb)]  # psibar(-g)...
            for j in range(3):
                # sum over chars {0, psi, -psi} of X(chi) w^{-chi.g}, chi.g = 0, j, -j
                tot = add(add(X0, xs[j]), [xb, winv(winv(xb)), winv(xb)][j])
                if tot[2] or tot[3] or tot[0] % 3 or tot[1] % 3: return False
            return True
        lo = [x for x in els if line_ok(x)]
        lineopts = [[x for x in lo if (y not in basis or is_w0unit(x))] for y in order]
        assign = [None] * len(order)
        def val(y_idx, k):  # value of chi = k * line_y (k = 1, 2) at w-exponent shift e: returns X(chi)
            x = assign[y_idx]; return x if k == 1 else sig3(x)
        def ok(t, rows):
            M = 3 ** t; npts = len(rows[0][1])
            for cpt in range(npts):
                tot = X0
                for pidx, idx in rows:
                    j = idx[cpt]  # psi . g for the line rep
                    x = assign[pidx]; xb = sig3(x)
                    a1 = x
                    for _ in range(j): a1 = winv(a1)
                    a2 = xb
                    for _ in range((-j) % 3): a2 = winv(a2)
                    tot = add(tot, add(a1, a2))
                if tot[2] or tot[3] or tot[0] % M or tot[1] % M: return False
            return True
        def leaf():
            pts = list(itertools.product(range(3), repeat=rk)); A = {}; Bv = {}
            for g in pts:
                tot = X0
                for y, x in zip(order, assign):
                    j = sum(u * v for u, v in zip(y, g)) % 3
                    a1 = x
                    for _ in range(j): a1 = winv(a1)
                    a2 = sig3(x)
                    for _ in range((-j) % 3): a2 = winv(a2)
                    tot = add(tot, add(a1, a2))
                assert tot[2] == 0 and tot[3] == 0 and tot[0] % 3 ** rk == 0 and tot[1] % 3 ** rk == 0
                A[g] = tot[0] // 3 ** rk; Bv[g] = tot[1] // 3 ** rk
            return A, Bv
        def dfs(i):
            if limit and stats['count'] >= limit: return
            if i == len(order):
                A, Bv = leaf(); stats['count'] += 1
                if collect is not None: collect.append((A, Bv))
                nz = [g for g in Bv if Bv[g]]
                if len(nz) == 1: stats['v_point'] += 1
                if all(abs(A[g]) <= 2 and abs(Bv[g]) <= 2 and abs(A[g] - Bv[g]) <= 2 for g in A): stats['box'] += 1; sols.append((A, Bv))
                return
            for x in lineopts[i]:
                assign[i] = x
                if all(ok(t, rows) for t, rows in closes[i]): dfs(i + 1)
            assign[i] = None
        dfs(0)
    return len(els), stats, sols
if __name__ == '__main__':
    rk, r, p = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    ne, st, sols = run(rk, r, p, None)
    print(f"F=Z_3^{rk} r={r} p={p}: elements of norm p in O_K: {ne}; normalised solutions X: {st['count']}, "
          f"with v supported on one point: {st['v_point']}, inside the SDS box: {st['box']}", flush=True)
    for A, Bv in sols[:3]: print('  box example A', list(A.values()), 'B', list(Bv.values()))
