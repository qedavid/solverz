"""Piece join on quotients (structure round, 2026-11-15), on top of pj.py.
For a subgroup W of the dual of U all of whose classes have complete lists, the contraction of D to (U / W-perp) x V is
|W|^-1 (c + sum over the classes of W), with entries in [-c', c'], c' = |U| / |W|. A *piece* is a tuple of column values
whose sum is |W| times a vector in {-c'..c'}^(U / W-perp). The join over the classes of W must have a solution; when it
has none the row is `none`. W = the whole dual is pj.py's join (c' = 1) and can also find sets.
This reaches rows whose piece list on the whole of U is too long and rows where some channel lists are cut."""
import os, sys, time, math, json, subprocess, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import pj
L = pj.L; J = pj.J; Cut = pj.Cut
MITM2 = os.path.join(HERE, 'mitm2.exe')
GAC = os.path.join(HERE, os.environ.get('PJ_GAC', 'gac2.exe'))


def get_lists(inv, k, lam, list_sec=20.0):
    """Like lists.get, but a cut channel list does not stop the others. steps[i] is None for a cut class."""
    caps = dict(J.CAPS, list_sec=list_sec, list_nodes=int(3_000_000 * max(1.0, list_sec / 10)))
    J._TAG[0] = 'pj_%d' % os.getpid()
    t0 = time.time(); row = J.Row(inv, k, lam)
    info = dict(U=row.uinv, V=row.vinv, n=row.n)
    if not row.P or row.nV == 1:
        return row, 'na', info, None
    okc, clist = J.contraction_list(row, t0 + list_sec * 0.4, caps, both_signs=False)
    info['contr'] = (okc, len(clist))
    if not okc:
        return row, 'contraction cut', info, None
    if not clist:
        return row, 'none: no contraction', info, None
    classes = row.classes(); classes.sort(key=lambda cl: (cl['u'], cl['rep']))
    steps = [np.repeat(np.array(clist, dtype=np.int64)[:, None, :], row.nU, axis=1)]
    info['ch'] = []; info['classes'] = classes
    deadline = t0 + list_sec
    cache = {}
    for cl in classes:
        if time.time() > deadline:
            info['ch'].append((cl['u'], 'cut')); steps.append(None); continue
        try:
            ok, X, ci = J.channel_list(row, cl, deadline, caps)
        except J.Cut as e:
            ok, X = False, None
        except Exception as e:
            ok, X = False, None
        if not ok:
            info['ch'].append((cl['u'], 'cut')); steps.append(None); continue
        info['ch'].append((cl['u'], len(X)))
        if len(X) == 0:
            return row, 'none: no channel u=%d' % cl['u'], info, None
        steps.append(J.channel_to_E(row, cl, X).reshape(len(X), row.nU, row.nV).astype(np.int64))
    return row, ('ok' if all(s is not None for s in steps) else 'partial'), info, steps


def mitm(A, B, N, c, cap, tag):
    d = A.shape[1]
    base = os.path.join(HERE, 'tmp', 'mitm_%s_%d' % (tag, os.getpid()))
    os.makedirs(os.path.dirname(base), exist_ok=True)
    with open(base + '.in', 'wb') as f:
        f.write(np.array([d, len(A), len(B), N, cap, c], dtype='<i4').tobytes())
        f.write(np.ascontiguousarray(A, dtype='<i4').tobytes())
        f.write(np.ascontiguousarray(B, dtype='<i4').tobytes())
    out = subprocess.run([MITM2, base + '.in', base + '.out'], capture_output=True, text=True).stdout.split()
    try:
        pairs = np.fromfile(base + '.out', dtype='<u4').reshape(-1, 2).astype(np.int64)
    finally:
        for ext in ('.in', '.out'):
            try:
                os.remove(base + ext)
            except OSError:
                pass
    if len(out) < 6 or out[0] != 'status':
        raise Cut('mitm2.exe failed')
    if out[1] != 'complete':
        raise Cut('too many pieces (mitm)')
    return pairs, int(out[5])


PIECES = os.path.join(HERE, 'pieces.exe')


def pieces_q(row, classes, vals, mod, bound, cap=3_000_000, deadline=None, tag='x'):
    """The piece list: depth first in Rust (pieces.exe); PJ_PIECES=numpy runs the breadth-first numpy version instead
    (same tests; used as a cross-check)."""
    mode = os.environ.get('PJ_PIECES', 'auto')
    if mode == 'numpy':
        return pieces_q_numpy(row, classes, vals, mod, bound, cap=cap, deadline=deadline, tag=tag)
    if mode == 'auto':
        # breadth first with the meet-in-the-middle tail first (best when no subgroup completes early), then depth first
        now = time.time(); end = deadline or (now + 60.0)
        try:
            return pieces_q_numpy(row, classes, vals, mod, bound, cap=cap, deadline=now + 0.3 * (end - now), tag=tag)
        except (Cut, MemoryError):
            pass
    d = vals[0].shape[1]; m = len(vals); nU = row.nU
    order, checks = J.plan(row, classes, [len(v) for v in vals[1:]], dict(J.CAPS))
    cls_of = {}
    for i, cl in enumerate(classes):
        for mem in cl['members']:
            cls_of[mem] = i
    posv = [0] + [ci + 1 for ci in order]                  # position -> index into vals
    pos_of = {v: p for p, v in enumerate(posv)}
    parts = [np.array([d, m, mod, bound, cap, int(max(1.0, (deadline - time.time()) if deadline else 60.0) * 1000)], dtype='<i4')]
    for p in range(m):
        a = np.ascontiguousarray(vals[posv[p]], dtype='<i4')
        parts.append(np.array([len(a)], dtype='<i4')); parts.append(a.ravel())
    for p in range(m):
        rest = posv[p + 1:]
        q0 = np.zeros(d, dtype=np.int64); gens = []
        for j in rest:
            q0 = q0 + vals[j][0].astype(np.int64)
            dj = (vals[j][1:].astype(np.int64) - vals[j][0].astype(np.int64)) % mod
            if len(dj):
                gens.append(np.unique(dj, axis=0))
        if not rest:
            dual = np.zeros((d, 0), dtype=np.int64)
        elif gens:
            T_ = L.spec.hnf_mod(np.concatenate(gens), mod)
            dual = L.spec.dual_basis(T_, mod).T % mod
            dual = dual[:, (dual != 0).any(axis=0)]
        else:
            dual = np.eye(d, dtype=np.int64)
        parts.append(np.array([dual.shape[1]], dtype='<i4')); parts.append((q0 % mod).astype('<i4'))
        parts.append(np.ascontiguousarray(dual, dtype='<i4').ravel())
    for p in range(m):
        tests = []
        if p >= 1:
            for W in checks[p - 1]:
                inW = sorted({cls_of[x] + 1 for x in W if x != 0})
                if len(inW) == len(classes):
                    continue
                tests.append([len(W), len(inW) + 1, 0] + [pos_of[j] for j in inW])
        parts.append(np.array([len(tests)], dtype='<i4'))
        for t in tests:
            parts.append(np.array(t, dtype='<i4'))
    base = os.path.join(HERE, 'tmp', 'pieces_%s_%d' % (tag, os.getpid()))
    os.makedirs(os.path.dirname(base), exist_ok=True)
    with open(base + '.in', 'wb') as f:
        for p_ in parts:
            f.write(p_.tobytes())
    out = subprocess.run([PIECES, base + '.in', base + '.out'], capture_output=True, text=True).stdout.split()
    try:
        Rp = np.fromfile(base + '.out', dtype='<i4').reshape(-1, m)
    finally:
        for ext in ('.in', '.out'):
            try:
                os.remove(base + ext)
            except OSError:
                pass
    if len(out) < 6 or out[0] != 'status':
        raise Cut('pieces.exe failed')
    if out[1] != 'complete':
        raise Cut('piece list cut (%s pieces, %s nodes)' % (out[3], out[5]))
    R = np.zeros((len(Rp), m), dtype=np.int32)
    R[:, posv] = Rp
    return R, int(out[5])


def pieces_q_numpy(row, classes, vals, mod, bound, cap=3_000_000, deadline=None, tag='x'):
    """Tuples (c value, one column value per class of the list `classes`) whose sum T satisfies T = 0 mod `mod` and
    |T| <= `bound` in every coordinate (vals[i]: (A_i, d) on the d = mod cosets; vals[0]: the contraction values).
    Class by class with: the box the remaining classes can reach, the lattice of their differences mod `mod`, the
    sub-subgroups completed (plan of join.py); the tail by meet in the middle. -> (R codes (T, m), nodes)."""
    d = vals[0].shape[1]; m = len(vals); nU = row.nU
    cc = bound // mod
    order, checks = J.plan(row, classes, [len(v) for v in vals[1:]], dict(J.CAPS))
    cls_of = {}
    for i, cl in enumerate(classes):
        for mem in cl['members']:
            cls_of[mem] = i
    lo = [v.min(axis=0).astype(np.int64) for v in vals]; hi = [v.max(axis=0).astype(np.int64) for v in vals]
    P = vals[0].astype(np.int64); C = np.arange(len(vals[0]), dtype=np.int32)[:, None]
    cols = [0]; nodes = len(P)
    rowcap = min(cap, 24_000_000 // d)
    for pos, ci in enumerate(order):
        tail = [j + 1 for j in order[pos:]]
        prod = 1
        for j in tail:
            prod *= len(vals[j])
        mb = min(1_500_000, 24_000_000 // d)
        if len(tail) >= 2 and prod <= mb and prod * len(P) > 4 * mb:
            SB = np.zeros((1, d), dtype=np.int64); CB = np.zeros((1, 0), dtype=np.int32)
            for j in tail:
                aj = vals[j].astype(np.int64)
                SB = (SB[:, None, :] + aj[None, :, :]).reshape(-1, d)
                CB = np.concatenate([np.repeat(CB, len(aj), axis=0),
                                     np.tile(np.arange(len(aj), dtype=np.int32), len(CB))[:, None]], axis=1)
            pairs, steps_ = mitm(P, SB, mod, cc, cap, tag)
            R = np.zeros((len(pairs), m), dtype=np.int32)
            R[:, cols] = C[pairs[:, 0]]; R[:, tail] = CB[pairs[:, 1]]
            return R, nodes + steps_
        vi = ci + 1; a = vals[vi].astype(np.int64)
        rest = [j + 1 for j in order[pos + 1:]]
        rlo = sum((lo[j] for j in rest), np.zeros(d, dtype=np.int64)); rhi = sum((hi[j] for j in rest), np.zeros(d, dtype=np.int64))
        dualT, q0 = None, np.zeros(d, dtype=np.int64)
        if rest:
            gens = []
            for j in rest:
                q0 = q0 + vals[j][0].astype(np.int64)
                dj = (vals[j][1:].astype(np.int64) - vals[j][0].astype(np.int64)) % mod
                if len(dj):
                    gens.append(np.unique(dj, axis=0))
            if gens:
                T_ = L.spec.hnf_mod(np.concatenate(gens), mod)
                dualT = L.spec.dual_basis(T_, mod).T % mod
            else:
                dualT = np.eye(d, dtype=np.int64)
        tests = []
        for W in checks[pos]:
            inW = sorted({cls_of[x] + 1 for x in W if x != 0})
            if len(inW) == len(classes):
                continue                                   # the whole subgroup: the final test
            tests.append((len(W), inW))
        newP, newC = [], []
        step = max(1, (16_000_000 // d) // max(1, len(a)))
        colpos = {c: k for k, c in enumerate(cols)}
        for st in range(0, len(P), step):
            if deadline and time.time() > deadline:
                raise Cut('piece list: time')
            Q = (P[st:st + step, None, :] + a[None, :, :]).reshape(-1, d)
            cd = np.concatenate([np.repeat(C[st:st + step], len(a), axis=0),
                                 np.tile(np.arange(len(a), dtype=np.int32), len(P[st:st + step]))[:, None]], axis=1)
            nodes += len(Q)
            L_, H_ = np.maximum(Q + rlo, -bound), np.minimum(Q + rhi, bound)
            ok = (np.floor_divide(H_, mod) >= -np.floor_divide(-L_, mod)).all(axis=1)     # a multiple of mod in [L, H]
            Q, cd = Q[ok], cd[ok]
            if dualT is not None and len(Q):
                ok = ((((Q + q0) % mod) @ dualT) % mod == 0).all(axis=1)
                Q, cd = Q[ok], cd[ok]
            for wsz, inW in tests:
                if not len(Q):
                    break
                PW = vals[0].astype(np.int64)[cd[:, 0]]
                for j in inW:
                    PW = PW + (a[cd[:, -1]] if j == vi else vals[j].astype(np.int64)[cd[:, colpos[j]]])
                ok = ((PW % wsz == 0) & (np.abs(PW) <= nU)).all(axis=1)
                Q, cd = Q[ok], cd[ok]
            if len(Q):
                newP.append(Q); newC.append(cd)
        cols.append(vi)
        if not newP:
            return np.zeros((0, m), dtype=np.int32), nodes
        P = np.concatenate(newP); C = np.concatenate(newC)
        if len(P) > rowcap:
            raise Cut('piece list too long at class %d of %d (%d)' % (pos + 1, len(order), len(P)))
    assert ((P % mod == 0) & (np.abs(P) <= bound)).all()
    R = np.zeros((len(P), m), dtype=np.int32)
    R[:, cols] = C
    return R, nodes


def solve(R, codes, asz, nV, join_sec, tag, cand=None, knodes=2_000_000, all_solutions=False):
    """gac search. -> (status sat|unsat|cut, nodes, solutions (lists of entry indices per class))."""
    m = len(codes)
    path = os.path.join(HERE, 'tmp', 'gac_%s_%d.bin' % (tag, os.getpid()))
    os.makedirs(os.path.dirname(path), exist_ok=True)
    parts = [np.array([m, nV, len(R), int(join_sec * 1000), knodes, int(all_solutions)], dtype='<i4'),
             np.array(asz, dtype='<i4'), np.ascontiguousarray(R, dtype='<i4').ravel()]
    for i in range(m):
        parts.append(np.array([len(codes[i])], dtype='<i4')); parts.append(np.ascontiguousarray(codes[i], dtype='<i4').ravel())
    for i in range(m):
        if cand is None or len(cand[i]) == len(codes[i]):
            parts.append(np.array([-1], dtype='<i4'))
        else:
            parts.append(np.array([len(cand[i])], dtype='<i4')); parts.append(np.asarray(cand[i], dtype='<i4'))
    with open(path, 'wb') as f:
        for p_ in parts:
            f.write(p_.tobytes())
    out = subprocess.run([GAC, path], capture_output=True, text=True).stdout.split(chr(10))
    try:
        os.remove(path)
    except OSError:
        pass
    h = out[0].split()
    if len(h) < 6 or h[0] != 'status':
        return 'failed', 0, []
    sols = [[int(x) for x in l.split()[1:]] for l in out[1:] if l.startswith('sol')]
    return h[1], int(h[3]), sols


def subgroups(row, classes, have, max_order=None):
    """Subgroups W of the dual (frozensets of dual indices) generated by at most three classes, all of whose classes
    have lists, of order >= 4, largest first. -> list of (W, class indices)."""
    cls_of = {}
    for i, cl in enumerate(classes):
        for mem in cl['members']:
            cls_of[mem] = i
    reps = [cl['rep'] for cl in classes]
    seen, out = set(), []
    base = frozenset([0])
    idx = [i for i in range(len(classes)) if have[i]]
    def add(W):
        if W in seen or len(W) < 4:
            return
        seen.add(W)
        inW = sorted({cls_of[x] for x in W if x != 0})
        if all(have[i] for i in inW) and (max_order is None or len(W) <= max_order):
            out.append((W, inW))
    gen1 = {}
    for i in idx:
        gen1[i] = J.subgroup_gen(row, base, reps[i]); add(gen1[i])
    pairs = list(itertools.combinations(idx, 2))
    if len(pairs) > 400:
        pairs = pairs[:400]
    gen2 = {}
    for i, j in pairs:
        W = J.subgroup_gen(row, gen1[i], reps[j]); gen2[(i, j)] = W; add(W)
    if len(idx) <= 14:
        for (i, j), W in list(gen2.items()):
            for l in idx:
                if l > j:
                    add(J.subgroup_gen(row, W, reps[l]))
    out.sort(key=lambda t: -len(t[0]))
    return out


def qjoin(row, info, steps, W, inW, join_sec, deadline, tag, res):
    """The join on the quotient by W-perp. -> 'unsat' | 'sat' | 'cut' | 'pieces cut'."""
    nU, nV = row.nU, row.nV
    cm = J.coset_map(row, W)                                   # x -> coset id of x + W-perp
    reps = [cm.index(c) for c in range(len(W))]
    classes = [info['classes'][i] for i in inW]
    sub = [steps[0][:, reps, :]] + [steps[i + 1][:, reps, :] for i in inW]
    vals, codes = zip(*[pj.alphabet(E) for E in sub])
    asz = [len(v) for v in vals]
    try:
        R, nodes = pieces_q(row, classes, list(vals), len(W), nU, deadline=min(deadline, time.time() + join_sec), tag=tag)
    except (Cut, MemoryError) as e:
        res.append(dict(W=len(W), classes=len(inW), out='pieces cut: ' + str(e)[:60])); return 'pieces cut'
    if len(R) == 0:
        res.append(dict(W=len(W), classes=len(inW), out='no piece')); return 'unsat'
    codes = [c.copy() for c in codes]
    st, gnodes, sols = solve(R, codes, asz, nV, max(1.0, min(join_sec, deadline - time.time())), tag)
    res.append(dict(W=len(W), classes=len(inW), pieces=len(R), sizes=[len(c) for c in codes], out=st, nodes=gnodes))
    return st


def decide(inv, k, lam, list_sec=20.0, join_sec=60.0, total_sec=None, caps=None):
    """Full piece join when every list is there and the piece list fits; otherwise (and when the full join is cut)
    the quotient joins. A quotient can only say `none`."""
    caps = caps or {}
    tag = caps.get('tag', 'x')
    t0 = time.time()
    row, st, info, steps = get_lists(inv, k, lam, list_sec)
    res = dict(U=info.get('U'), V=info.get('V'), n=info.get('n'), contr=info.get('contr'), ch=info.get('ch'),
               list_sec=round(time.time() - t0, 2))
    if st.startswith('none'):
        res.update(status='none', reason=st); return res
    if st not in ('ok', 'partial'):
        res.update(status='undecided', reason=st); return res
    total_sec = total_sec or (2.5 * join_sec)
    deadline = time.time() + total_sec
    classes = info['classes']
    have = [s is not None for s in steps[1:]]
    res['lists'] = '%d of %d' % (sum(have), len(have))
    full_reason = 'lists cut'
    if st == 'ok' and not caps.get('skip_full'):
        r = pj.decide_lists(row, info, steps, join_sec, caps=dict(caps, piece_sec=join_sec))
        res.update({a: b for a, b in r.items() if a not in ('status', 'reason')})
        if r['status'] != 'undecided':
            res.update(status=r['status'], reason=r['reason']); return res
        full_reason = r['reason']
    res['full'] = full_reason
    tried = []
    subs = subgroups(row, classes, have, max_order=row.nU - 1 if st == 'ok' else None)
    res['subgroups'] = len(subs)
    sig_count = {}
    for W, inW in subs:
        if time.time() > deadline - 1:
            break
        sig = (len(W), tuple(sorted(classes[i]['u'] for i in inW)), tuple(sorted(len(steps[i + 1]) for i in inW)))
        if sig_count.get(sig, 0) >= 2:
            continue                                        # same shape tried twice already (skipping loses no soundness)
        sig_count[sig] = sig_count.get(sig, 0) + 1
        out = qjoin(row, info, steps, W, inW, join_sec / 2, deadline, tag, tried)
        if out == 'unsat':
            res['quot'] = tried
            res.update(status='none', reason='quotient piece join empty (subgroup of order %d of the dual of U, %d classes)' % (len(W), len(inW)))
            return res
    res['quot'] = tried
    res.update(status='undecided', reason=full_reason + '; quotient joins: ' + (', '.join(sorted({t['out'][:10] for t in tried})) or 'none tried'))
    return res


if __name__ == '__main__':
    inv, k, lam = J.parse_key(sys.argv[1])
    r = decide(inv, k, lam, float(sys.argv[2]) if len(sys.argv) > 2 else 20.0, float(sys.argv[3]) if len(sys.argv) > 3 else 60.0,
               caps=dict(skip_full='--quot' in sys.argv))
    print(json.dumps(r, default=str))
