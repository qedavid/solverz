"""H98: second method, DFS with interval pruning over unions of rational classes (chi(N) in {r,s} for chi != 1, |N| = m).
Usage: python dfs.py shape m r s [first|all] [cap_seconds]"""
import sys, time, math
import numpy as np
import pdscore as P

def run(shape, m, r, s, mode='all', cap=3600):
    xc, yc, A = P.char_matrix(shape)
    order = sorted(range(len(xc)), key=lambda j: (-len(xc[j]), j))
    A = np.array(A, dtype=np.int64)[:, order]; xc = [xc[j] for j in order]
    nC = len(xc); sz = np.array([len(c) for c in xc])
    pos = np.where(A > 0, A, 0); negA = np.where(A < 0, A, 0)
    possuf = np.zeros((nC + 1, A.shape[0]), dtype=np.int64); negsuf = np.zeros_like(possuf)
    for i in range(nC - 1, -1, -1):
        possuf[i] = possuf[i + 1] + pos[:, i]; negsuf[i] = negsuf[i + 1] + negA[:, i]
    # reach[i][t]: some subset of classes i.. has total size t
    reach = [[False] * (m + 1) for _ in range(nC + 1)]; reach[nC][0] = True
    for i in range(nC - 1, -1, -1):
        for t in range(m + 1):
            reach[i][t] = reach[i + 1][t] or (sz[i] <= t and reach[i + 1][t - sz[i]])
    lo, hi = min(r, s), max(r, s)
    sols = []; nodes = [0]; t0 = time.time(); cut = [False]
    chosen = []
    def feasible(cur, i):
        a = cur + negsuf[i]; b = cur + possuf[i]
        return bool(np.all(((a <= r) & (r <= b)) | ((a <= s) & (s <= b))))
    def rec(i, rem, cur):
        nodes[0] += 1
        if cut[0] or (mode == 'first' and sols): return
        if nodes[0] % 4096 == 0 and time.time() - t0 > cap: cut[0] = True; return
        if rem == 0:
            if np.all((cur == r) | (cur == s)): sols.append(list(chosen))
            return
        if i == nC or not reach[i][rem]: return
        if not feasible(cur, i): return
        if sz[i] <= rem and reach[i + 1][rem - sz[i]]:
            chosen.append(i); rec(i + 1, rem - sz[i], cur + A[:, i]); chosen.pop()
        rec(i + 1, rem, cur)
    rec(0, m, np.zeros(A.shape[0], dtype=np.int64))
    return xc, sols, nodes[0], cut[0], time.time() - t0

if __name__ == '__main__':
    shape = [int(a) for a in sys.argv[1].split(',')]
    m, r, s = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    mode = sys.argv[5] if len(sys.argv) > 5 else 'all'
    cap = float(sys.argv[6]) if len(sys.argv) > 6 else 3600
    xc, sols, nodes, cut, secs = run(shape, m, r, s, mode, cap)
    mu = m + r * s; lam = mu + r + s
    ok = sum(P.pds_check([x for j in S for x in xc[j]], shape, m, lam, mu) for S in sols)
    print('RESULT shape=%s PDS(%d,%d,%d,%d) mode=%s %s nodes=%d sols=%d direct_ok=%d secs=%.1f' % (
        shape, math.prod(shape), m, lam, mu, mode, 'CUT' if cut else 'complete', nodes, len(sols), ok, secs))
    for S in sols[:2]: print('SET', sorted(x for j in S for x in xc[j]))
