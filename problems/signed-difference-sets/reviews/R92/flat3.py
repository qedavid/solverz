# Independent exact enumeration of integer F on Z_3^r with |chi(F)|^2 = n for every chi != 1
# (flat spectrum), from the Fourier side, integer arithmetic only (no floats).
# Z[omega] element (c, d) = c + d*omega.  Lines of the dual: canonical y (first nonzero coord = 1).
# Normalisation (valid WLOG): translations make the unit of X on each basis line e_i lie in {+1,-1};
# GL(r,3) (e_i -> -e_i) lets each e_i carry a value whose type is the one of the first norm element.
# Set NORM=0 to switch normalisation off (for cross-checks).
import itertools, sys, math
def mul_omega_inv(x):  # (c + d w) * w^2
    c, d = x; return (d - c, -c)
def tr(x): return 2 * x[0] - x[1]
def norm(x): c, d = x; return c * c - c * d + d * d
def elements_of_norm(n):
    B = int(2 * math.isqrt(n) + 3)
    return [(c, d) for c in range(-B, B + 1) for d in range(-B, B + 1) if norm((c, d)) == n]
def canon(y):
    f = next(v for v in y if v)
    return y if f == 1 else tuple((-v) % 3 for v in y)
def span(vs, r):
    S = set()
    for co in itertools.product(range(3), repeat=len(vs)):
        S.add(tuple(sum(a * v[i] for a, v in zip(co, vs)) % 3 for i in range(r)))
    return S
def rank(vs, r):
    return round(math.log(len(span(vs, r)), 3))
import functools
@functools.lru_cache(None)
def setup(r):
    pts = list(itertools.product(range(3), repeat=r))
    lines = [y for y in pts if any(y) and canon(y) == y]
    basis = [tuple(1 if i == j else 0 for i in range(r)) for j in range(r)]
    # order: lines of span(e1..ej) for growing j
    order = []
    for j in range(1, r + 1):
        S = span(basis[:j], r)
        for y in lines:
            if y in S and y not in order: order.append(y)
    pos = {y: i for i, y in enumerate(order)}
    # all subspaces of dim >= 2, grown one vector at a time from lines (deduplicated by their line sets)
    subs = {}
    level = {frozenset([y]): [y] for y in order}
    for t in range(2, r + 1):
        nxt = {}
        for S, vs in level.items():
            for y in order:
                if y in S: continue
                ws = vs + [y]
                T = frozenset(canon(z) for z in span(ws, r) if any(z))
                if T not in nxt: nxt[T] = ws
        for T, vs in nxt.items():
            coeff = {}
            for co in itertools.product(range(3), repeat=t):
                yy = tuple(sum(a * v[i] for a, v in zip(co, vs)) % 3 for i in range(r))
                if any(yy) and canon(yy) == yy: coeff[yy] = co
            cs = list(itertools.product(range(3), repeat=t))
            rows = [(pos[yy], [sum(a * c for a, c in zip(coeff[yy], cc)) % 3 for cc in cs]) for yy in T]
            subs[T] = (t, rows)
        level = nxt
    closes = [[] for _ in order]
    for S, (t, rows) in subs.items():
        closes[max(p for p, _ in rows)].append((t, rows))
    return order, closes
def enumerate_flat(r, n, s, NORM=1, limit=None):
    els = elements_of_norm(n)
    opts = [(x, [tr(x), tr(mul_omega_inv(x)), tr(mul_omega_inv(mul_omega_inv(x)))]) for x in els]
    order, closes = setup(r)
    basis = [tuple(1 if i == j else 0 for i in range(r)) for j in range(r)]
    x0 = els[0]
    lineopts = []
    for y in order:
        o = [ob for ob in opts if all((s + ob[1][j]) % 3 == 0 for j in range(3))]  # Z_3 quotient integral
        if NORM and y in basis:
            o = [ob for ob in o if ob[0] in [(x0[0], x0[1]), (-x0[0], -x0[1])]]
        lineopts.append(o)
    L = len(order); assign = [None] * L; sols = []
    mod = [3 ** t for t in range(r + 1)]
    def ok(t, rows):
        M = mod[t]; npts = len(rows[0][1])
        for c in range(npts):
            tot = s
            for p_, idx in rows: tot += assign[p_][1][idx[c]]
            if tot % M: return False
        return True
    def dfs(i):
        if limit and len(sols) >= limit: return
        if i == L:
            sols.append([a[0] for a in assign]); return
        for ob in lineopts[i]:
            assign[i] = ob
            if all(ok(t, rows) for t, rows in closes[i]): dfs(i + 1)
        assign[i] = None
    dfs(0)
    return order, sols
def values(order, sol, s, r):
    pts = list(itertools.product(range(3), repeat=r)); F = {}
    for g in pts:
        tot = s
        for y, x in zip(order, sol):
            j = sum(a * b for a, b in zip(y, g)) % 3
            z = x
            for _ in range(j): z = mul_omega_inv(z)
            tot += tr(z)
        assert tot % 3 ** r == 0
        F[g] = tot // 3 ** r
    return F
if __name__ == '__main__':
    r, n = int(sys.argv[1]), int(sys.argv[2])
    for s in range(3 ** r):
        order, sols = enumerate_flat(r, n, s)
        if sols: print('r', r, 'n', n, 's mod 3^r', s, 'normalised solutions', len(sols), flush=True)
