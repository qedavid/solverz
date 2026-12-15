"""Lists for a row (contraction on V, one channel list per Galois class of characters of U), from the ANT round's engine
(copies of join.py and spec4.py in this folder). Returns integer arrays E_i[j, x, h] with |U| D(x, h) = sum_i E_i[sel_i, x, h]."""
import os, sys, time
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1'); os.environ.setdefault('MKL_NUM_THREADS', '1')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import join as J, spec4 as spec
spec.install(hybrid_sec=0.5)

def get(inv, k, lam, list_sec=20.0):
    """-> (row, status, info, steps); steps = [E0 (contraction, both signs folded: s > 0 only), E1, ...] or None."""
    caps = dict(J.CAPS, list_sec=list_sec, list_nodes=int(3_000_000 * max(1.0, list_sec / 10)))
    J._TAG[0] = 'pj_%d' % os.getpid()
    t0 = time.time(); row = J.Row(inv, k, lam)
    info = dict(U=row.uinv, V=row.vinv, n=row.n)
    if not row.P or row.nV == 1: return row, 'na', info, None
    okc, clist = J.contraction_list(row, t0 + list_sec * 0.5, caps, both_signs=False)
    info['contr'] = (okc, len(clist))
    if not okc: return row, 'contraction cut', info, None
    if not clist: return row, 'none: no contraction', info, None
    classes = row.classes(); classes.sort(key=lambda cl: (cl['u'], cl['rep']))
    steps = [np.repeat(np.array(clist, dtype=np.int64)[:, None, :], row.nU, axis=1)]
    info['ch'] = []
    deadline = t0 + list_sec
    for cl in classes:
        try: ok, X, ci = J.channel_list(row, cl, deadline, caps)
        except J.Cut as e: ok, X, ci = False, None, dict(cut=str(e))
        if not ok: info['ch'].append((cl['u'], 'cut')); return row, 'channel cut u=%d' % cl['u'], info, None
        info['ch'].append((cl['u'], len(X)))
        if len(X) == 0: return row, 'none: no channel u=%d' % cl['u'], info, None
        E = J.channel_to_E(row, cl, X).reshape(len(X), row.nU, row.nV).astype(np.int64)
        steps.append(E)
    info['classes'] = classes
    return row, 'ok', info, steps

if __name__ == '__main__':
    inv, k, lam = J.parse_key(sys.argv[1])
    row, st, info, steps = get(inv, k, lam, float(sys.argv[2]) if len(sys.argv) > 2 else 20.0)
    print(st, {a: b for a, b in info.items() if a != 'classes'})
    if steps:
        for E in steps:
            cols = E.transpose(0, 2, 1).reshape(-1, row.nU)
            print(E.shape, 'distinct column values', len(np.unique(cols, axis=0)), 'nonzero columns per entry', np.bincount((np.abs(E).sum(axis=1) > 0).sum(axis=1)).tolist()[:12])
