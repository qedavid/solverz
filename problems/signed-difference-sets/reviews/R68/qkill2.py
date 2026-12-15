"""Lemma-free C3 check on a quotient Q (order w, fibre h = v/w) by the complement X = hQ - Y (0 <= X <= 2h,
X X^(-1) = n + mu h Q, sum X = wh - s, mu = v - 2s + lam).  Generic: every multiset of positive values with the
right sum and sum of squares; values placed largest first (equal values at increasing positions), the first one at 0
(translation); partial autocorrelations are sums of nonnegative terms, so ac > target prunes.  Complete."""
import sys, math, itertools
def multisets(S, S2, cap, maxv=None):
    maxv = cap if maxv is None else maxv
    if S == 0: 
        if S2 == 0: yield []
        return
    for a in range(min(maxv, S), 0, -1):
        if a * a > S2: continue
        for rest in multisets(S - a, S2 - a * a, cap, a): yield [a] + rest
def run(qdims, v, k, lam):
    w = math.prod(qdims); h = v // w; n = k - lam; s = math.isqrt(k + lam * (v - 1)); mu = v - 2 * s + lam
    off = mu * h; S = w * h - s; S2 = n + off
    pts = list(itertools.product(*[range(t) for t in qdims])); ix = {p: i for i, p in enumerate(pts)}
    sub = [[ix[tuple((a - b) % m for a, b, m in zip(x, y, qdims))] for y in pts] for x in pts]
    found = []; nodes = 0
    for vals in multisets(S, S2, 2 * h):
        pos = []; ac = [0] * w
        def dfs(t, start):
            nonlocal nodes
            nodes += 1
            if t == len(vals):
                if all(ac[g] == off for g in range(1, w)): found.append((list(vals), list(pos)))
                return
            lo = 0 if t == 0 else (start if vals[t] == vals[t - 1] else 1)
            rng = [0] if t == 0 else range(lo, w)
            for p in rng:
                if p in pos: continue
                ok = True; touched = []
                for q, val in zip(pos, vals):
                    add = val * vals[t]
                    for g in (sub[p][q], sub[q][p]):
                        ac[g] += add; touched.append((g, add))
                        if ac[g] > off: ok = False
                if ok:
                    pos.append(p); dfs(t + 1, p + 1); pos.pop()
                for g, add in touched: ac[g] -= add
        dfs(0, 1)
    return found, nodes, dict(h=h, S=S, S2=S2, off=off, multisets=list(multisets(S, S2, 2 * h)))
if __name__ == '__main__':
    qd = [int(t) for t in sys.argv[1].split(',')]; v, k, lam = map(int, sys.argv[2:5])
    f, nd, info = run(qd, v, k, lam)
    print(sys.argv[1:], info, 'X found', len(f), 'nodes', nd, f[:2])
