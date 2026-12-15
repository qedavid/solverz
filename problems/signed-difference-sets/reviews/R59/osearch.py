"""Own exact orbit search (independent of F2/oslat): all D_H in Z[H] constant on the orbits of a unit group U, |coef| <= K,
sum s (WLOG +s: D -> -D), D_H D_H^(-1) = n + lam K H.  Meet in the middle on (sum, sum of squares), then the r quadratic
forms (difference counts between orbits) checked exactly in int64.  Usage: python osearch.py out.tsv v k lam fH gens [cap]"""
import sys, os, math, itertools
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mfi import Grp, closure, cyc, factor

def search(v, k, lam, fH, U, cap=2 * 10**8, maxsol=10):
    n = k - lam; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    G = Grp(fH); K = v // G.N; Q = n + lam * K
    orbs, lab = G.orbits(U); r = len(orbs); w = np.array([len(o) for o in orbs])
    A = G.add(); ng = G.neg()
    # N[k, i, j] = #{x in O_i, y in O_j : x - y = rep_k}
    rep = np.array([o[0] for o in orbs]); repk = -np.ones(G.N, dtype=np.int64); repk[rep] = np.arange(r)
    N = np.zeros((r, r, r), dtype=np.int64)
    for i in range(r):
        for j in range(r):
            d = A[np.array(orbs[i])[:, None], ng[np.array(orbs[j])][None, :]].ravel()
            kk = repk[d]; kk = kk[kk >= 0]
            np.add.at(N[:, i, j], kk, 1)
    tgt = np.full(r, lam * K, dtype=np.int64); tgt[repk[0]] = Q
    vals = [[a for a in range(-K, K + 1) if a * a * w[i] <= Q] for i in range(r)]
    order = sorted(range(r), key=lambda i: -len(vals[i]))
    # split into halves with balanced product of choices
    half1, half2, p1, p2 = [], [], 1, 1
    for i in order:
        if p1 <= p2: half1.append(i); p1 *= len(vals[i])
        else: half2.append(i); p2 *= len(vals[i])
    def enum(h):
        arrs = [np.zeros((1, 0), dtype=np.int64)]; X = np.zeros((1, 0), dtype=np.int64); qq = np.zeros(1, dtype=np.int64)
        for i in h:
            vv = np.array(vals[i], dtype=np.int64)
            X = np.concatenate([np.repeat(X, len(vv), 0), np.tile(vv, len(X))[:, None]], 1)
            qq = np.repeat(qq, len(vv)) + np.tile(vv * vv * w[i], len(qq))
            keep = qq <= Q; X = X[keep]; qq = qq[keep]
            if len(X) > 4 * 10**6: raise OverflowError
        return X, qq, X @ w[h]
    X1, q1, s1 = enum(half1); X2, q2, s2 = enum(half2)
    key2 = {}
    for idx, kv in enumerate(zip(q2.tolist(), s2.tolist())): key2.setdefault(kv, []).append(idx)
    sols = []; cand = 0; buf1 = []; buf2 = []
    def flush():
        nonlocal buf1, buf2
        if not buf1: return
        a = np.zeros((len(buf1), r), dtype=np.int64)
        a[:, half1] = X1[buf1]; a[:, half2] = X2[buf2]
        for kk in range(r):                      # filter one quadratic form at a time
            c = np.einsum('mi,ij,mj->m', a, N[kk], a); a = a[c == tgt[kk]]
            if not len(a): break
        for row in a: sols.append(row.tolist())
        buf1, buf2 = [], []
    for i1 in range(len(X1)):
        lst = key2.get((Q - int(q1[i1]), s - int(s1[i1])))
        if not lst: continue
        cand += len(lst)
        if cand > cap: raise OverflowError
        buf1.extend([i1] * len(lst)); buf2.extend(lst)
        if len(buf1) > 200000: flush()
        if len(sols) >= maxsol: break
    flush()
    return dict(r=r, K=K, Q=Q, s=s, half=(len(X1), len(X2)), cand=cand, sols=sols, orbs=orbs, G=G)

if __name__ == "__main__":
    out, v, k, lam = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    fH = [int(x) for x in sys.argv[5].split(',')]; gens = [int(x) for x in sys.argv[6].split(',')] if sys.argv[6] != '-' else []
    cap = int(sys.argv[7]) if len(sys.argv) > 7 else 2 * 10**8
    n = k - lam; ex = math.lcm(*fH)
    M0 = None
    for p in factor(n):
        c = cyc(p, ex); M0 = c if M0 is None else M0 & c
    U = closure(list(M0) + gens, ex)
    try:
        R = search(v, k, lam, fH, U, cap); st = 'FOUND' if R['sols'] else 'NONE'
        msg = f"r={R['r']} K={R['K']} Q={R['Q']} s={R['s']} halves={R['half']} cand={R['cand']} sols={len(R['sols'])}"
    except OverflowError:
        st, msg = 'CUT', f'cap={cap}'
    open(out, 'a').write(f"{v},{k},{lam}\t{fH}\t|U|={len(U)}\t{st}\t{msg}\n")
    print(st, msg)
