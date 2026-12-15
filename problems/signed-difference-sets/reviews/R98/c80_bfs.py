"""Level-by-level (BFS) version of c80_join.search, with vectorised integrality tests; prints partial counts."""
import sys, time; sys.path.insert(0, '.')
import numpy as np
from c80_join import triples, setup
def bfs(us, r, q, s, verbose=True):
    U, T, neg, subs = setup(us); N = len(U); T = np.array(T)
    reps = [a for a in range(N) if a <= neg[a]]
    lists = {a: np.array(triples(q, r, s if a == 0 else q) + (triples(q, r, -q) if a else []), np.int64).reshape(-1, 3) for a in reps}
    order = [0]; left = set(reps) - {0}
    done = lambda S: set(S) | {neg[x] for x in S}
    while left:
        cov = done(order)
        best = max(sorted(left), key=lambda a: (sum(1 for H in subs if H <= cov | done([a]) and not H <= cov), -len(lists[a])))
        order.append(best); left.remove(best)
    # state: array (P, N, 3) of channel values (0 where unassigned)
    st = np.zeros((1, N, 3), np.int64)
    for i, a in enumerate(order):
        L = lists[a]; P = len(st)
        new = np.repeat(st, len(L), axis=0); tl = np.tile(L, (P, 1))
        new[:, a, :] = tl; new[:, neg[a], :] = tl
        cov, prev = done(order[:i + 1]), done(order[:i])
        for H in [sorted(H) for H in subs if H <= cov and not H <= prev] + ([list(range(N))] if len(cov) == N and len(prev) < N else []):
            H = sorted(set(H)); h = len(H)
            vals = np.einsum('hu,phc->puc', T[H, :], new[:, H, :])
            keep = (vals % h == 0).all(axis=(1, 2)); new = new[keep]
        st = new
        if len(st) > 3_000_000: print("level", i, "partials", len(st), "STOP (cap)", flush=True); return -1
        if verbose: print('level', i, 'char', a, 'list', len(L), 'partials', len(st), flush=True)
        if len(st) == 0: break
    return len(st)
if __name__ == '__main__':
    us = [int(x) for x in sys.argv[1].split(',')]; r, q = int(sys.argv[2]), int(sys.argv[3])
    for s in [int(x) for x in sys.argv[4:]]:
        t0 = time.time(); print(us, r, q, 's', s, 'joins', bfs(us, r, q, s, False), '%.1fs' % (time.time() - t0), flush=True)
