"""Lemma-free C3 check on a quotient Q = G/H (|H| = h) by the complement: X = h*Q - Y >= 0, entries <= 2h,
X X^(-1) = n + mu*h*Q with mu = v - 2s + lam, sum X = |Q| h - s.  Complete DFS (point order, partial autocorrelations
are sums of nonnegative terms, so exceeding the target prunes); up to translation via X(0) >= 1.
Counts every X; a C3 vector Y (|Y| <= h, Y Y^(-1) = n + lam h Q, sum +s) exists iff an X exists."""
import sys, math, itertools
def run(qdims, v, k, lam, maxnodes=10**8):
    w = math.prod(qdims); h = v // w; n = k - lam; s = math.isqrt(k + lam * (v - 1)); mu = v - 2 * s + lam
    tgt = n + mu * h; off = mu * h; S = w * h - s; S2 = tgt         # sum X, sum X^2 (identity coefficient)
    pts = list(itertools.product(*[range(t) for t in qdims])); ix = {p: i for i, p in enumerate(pts)}
    sub = [[ix[tuple((a - b) % m for a, b, m in zip(x, y, qdims))] for y in pts] for x in pts]   # sub[i][j] = i - j
    X = [0] * w; ac = [0] * w; found = []; nodes = [0]
    def dfs(i, sm, sq):
        nodes[0] += 1
        if nodes[0] > maxnodes: raise RuntimeError('nodes')
        if i == w:
            if sm == S and sq == S2 and all(ac[g] == off for g in range(1, w)): found.append(list(X))
            return
        for val in range(0, 2 * h + 1):
            if i == 0 and val == 0: continue
            if sm + val > S or sq + val * val > S2: break
            if val:
                ok = True; touched = []
                for j in range(i):
                    if X[j]:
                        add = val * X[j]
                        for g in (sub[i][j], sub[j][i]):
                            ac[g] += add; touched.append((g, add))
                            if ac[g] > off: ok = False
                if ok:
                    X[i] = val; dfs(i + 1, sm + val, sq + val * val); X[i] = 0
                for g, add in touched: ac[g] -= add
            else:
                dfs(i + 1, sm, sq)
    dfs(0, 0, 0)
    return found, nodes[0], dict(h=h, S=S, S2=S2, off=off)
if __name__ == '__main__':
    qd = [int(t) for t in sys.argv[1].split(',')]; v, k, lam = map(int, sys.argv[2:5])
    f, nd, info = run(qd, v, k, lam)
    print(sys.argv[1:], info, 'solutions(X(0)>=1)', len(f), 'nodes', nd)
