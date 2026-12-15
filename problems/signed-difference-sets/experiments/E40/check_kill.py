"""Independent check of a KILL of E40 at l = 2 on a quotient Q = Z_9 x Z_3 (p = 3), separate from x_tomo_cyc.
Usage: python check_kill.py v k lambda. Its own enumeration of every admissible contraction (Result lem:contraction) to
Z_9 and to Z_3 x Z_3 (all translates), then every D on Q with 3 D(t,u) = sum_j Y_j(t - 3ju) + U(t mod 3, u) - Z(t mod 3),
Z the contraction of U to Z_3 (and of every Y_j). D must be integral, |D| <= v/27, sum |D| <= k with k - sum |D| even,
and have the autocorrelation lambda v/27. Prints the list sizes and the number of such D (0 confirms the KILL)."""
import itertools, math, sys
v, k, lam = (int(x) for x in sys.argv[1:4])
n = k - lam
s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)

def admissible(shape):
    """All a on prod Z_m (shape) with |a| <= c, sum s, autocorrelation n delta + lam c, sum |a| <= k of k's parity."""
    order = math.prod(shape); c = v // order
    sq, tgt = k + lam * (c - 1), lam * c
    elems = list(itertools.product(*[range(m) for m in shape]))
    idx = {e: i for i, e in enumerate(elems)}
    add = [[idx[tuple((x + y) % m for x, y, m in zip(a, b, shape))] for b in elems] for a in elems]
    out = []
    a = [0] * order
    def dfs(i, rs, rq):
        r = order - i
        if r == 0:
            if rs == 0 and rq == 0:
                if sum(map(abs, a)) <= k and (k - sum(map(abs, a))) % 2 == 0 and \
                   all(sum(a[x] * a[add[x][g]] for x in range(order)) == tgt for g in range(1, order)):
                    out.append(tuple(a))
            return
        for y in range(-c, c + 1):
            nq, ns = rq - y * y, rs - y
            if nq < 0: continue
            if ns * ns > (r - 1) * nq: continue
            if abs(ns) > (r - 1) * c: continue
            a[i] = y; dfs(i + 1, ns, nq)
        a[i] = 0
    dfs(0, s, sq)
    return out, elems

Y9, _ = admissible([9])
U33, e33 = admissible([3, 3])
print(f"Z_9: {len(Y9)} admissible contractions; Z_3^2: {len(U33)}")
byz = {}
for y in Y9:
    byz.setdefault(tuple(sum(y[r + 3 * i] for i in range(3)) for r in range(3)), []).append(y)
iu = {e: i for i, e in enumerate(e33)}
c2 = v // 27; sq2, tgt2 = k + lam * (c2 - 1), lam * c2
Q = [(t, u) for t in range(9) for u in range(3)]
found = integral = 0
for U in U33:
    Z = tuple(sum(U[iu[(r, w)]] for w in range(3)) for r in range(3))
    cands = byz.get(Z, [])
    for Ys in itertools.product(cands, repeat=3):
        D = []
        ok = True
        for t, u in Q:
            tot = sum(Ys[j][(t - 3 * j * u) % 9] for j in range(3)) + U[iu[(t % 3, u)]] - Z[t % 3]
            if tot % 3: ok = False; break
            d = tot // 3
            if abs(d) > c2: ok = False; break
            D.append(d)
        if not ok: continue
        integral += 1
        ab = sum(map(abs, D))
        if ab > k or (k - ab) % 2: continue
        ac = [sum(D[i] * D[((Q[i][0] + g[0]) % 9) * 3 + (Q[i][1] + g[1]) % 3] for i in range(27)) for g in Q[1:]]
        assert sum(D) == s and sum(x * x for x in D) == sq2
        if all(x == tgt2 for x in ac): found += 1
print(f"D on Z_9 x Z_3 in the box: {integral}; admissible: {found}")
