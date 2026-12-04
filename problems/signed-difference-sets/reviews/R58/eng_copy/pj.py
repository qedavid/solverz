"""Piece join (structure round, 2026-11-15). G = U x V, D = sum_h f_h [h], f_h in {0,+-1}^U (the fibres).
Lists: contraction c on V and one channel list per Galois class of characters of U (lists.py). Every list entry gives one
column value per h; a tuple of column values (one per class) is a *piece* if it is the spectrum of a {0,+-1} fibre:
the column vectors sum into |U| * {0,+-1}^U. The pieces R are listed once (meet in the middle over the classes'
column alphabets) and stored as a trie in search order; the join is a DFS over the classes in which every column must
stay on a trie node (the exact prefix projection of the fibre condition, for any |U|)."""
import os, sys, time, math, itertools, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import lists as L
J = L.J


class Cut(Exception):
    pass


def alphabet(E):
    N, nU, nV = E.shape
    cols = np.ascontiguousarray(E.transpose(0, 2, 1).reshape(-1, nU))
    vals, inv = np.unique(cols, axis=0, return_inverse=True)
    return vals.astype(np.int32), inv.reshape(N, nV).astype(np.int32)


FIB = os.path.join(HERE, 'fibres.exe')


def kernels(row, classes):
    """K_i[y][x] = sum over the characters chi of class i of chi(y - x); K_0 = all ones (the contraction)."""
    CH = np.exp(2j * np.pi * row.pair / row.expU)          # CH[c][x] = chi_c(x)
    out = [np.ones((row.nU, row.nU), dtype=np.int64)]
    for cl in classes:
        M = CH[cl['members']]                                # (|class|, nU)
        K = (M.T @ M.conj()).real                            # K[y][x] = sum chi(y) conj chi(x)
        Ki = np.rint(K).astype(np.int64)
        assert np.abs(K - Ki).max() < 1e-6
        out.append(Ki)
    return out


def pieces_fib(row, classes, vals, cap=3_000_000, msec=60_000, tag='x'):
    """Cell-by-cell variant (fibres.exe): slow when the alphabets are small; kept for cross-checks."""
    import subprocess
    Ks = kernels(row, classes)
    path = os.path.join(HERE, 'tmp', 'fib_%s_%d.txt' % (tag, os.getpid()))
    os.makedirs(os.path.dirname(path), exist_ok=True)
    NL = chr(10)
    with open(path, 'w') as f:
        f.write('%d %d %d %d' % (row.nU, len(vals), cap, msec) + NL)
        for K, a in zip(Ks, vals):
            f.write('%d' % len(a) + NL)
            f.write(' '.join(map(str, K.ravel().tolist())) + NL)
            f.write(' '.join(map(str, np.asarray(a).ravel().tolist())) + NL)
    out = subprocess.run([FIB, path], capture_output=True, text=True).stdout
    try:
        os.remove(path)
    except OSError:
        pass
    head, _, body = out.partition(NL)
    h = head.split()
    if not h or h[0] != 'status':
        raise Cut('fibres.exe failed')
    status, count, nodes = h[1], int(h[3]), int(h[5])
    if status != 'complete':
        raise Cut('piece list cut (%d pieces, %d nodes)' % (count, nodes))
    R = np.array(body.split(), dtype=np.int32).reshape(-1, len(vals)) if count else np.zeros((0, len(vals)), dtype=np.int32)
    return R, nodes


MITM = os.path.join(HERE, 'mitm.exe')
GAC = os.path.join(HERE, os.environ.get('PJ_GAC', 'gac2.exe'))
MITM_B = 1_500_000


def mitm(A, B, N, cap, tag):
    """Pairs (a, b) with A[a] + B[b] in N * {0,+-1}^d. -> (pairs (T, 2), steps)."""
    import subprocess
    d = A.shape[1]
    base = os.path.join(HERE, 'tmp', 'mitm_%s_%d' % (tag, os.getpid()))
    os.makedirs(os.path.dirname(base), exist_ok=True)
    with open(base + '.in', 'wb') as f:
        f.write(np.array([d, len(A), len(B), N, cap], dtype='<i4').tobytes())
        f.write(np.ascontiguousarray(A, dtype='<i4').tobytes())
        f.write(np.ascontiguousarray(B, dtype='<i4').tobytes())
    out = subprocess.run([MITM, base + '.in', base + '.out'], capture_output=True, text=True).stdout.split()
    try:
        pairs = np.fromfile(base + '.out', dtype='<u4').reshape(-1, 2).astype(np.int64)
    finally:
        for ext in ('.in', '.out'):
            try:
                os.remove(base + ext)
            except OSError:
                pass
    if len(out) < 6 or out[0] != 'status':
        raise Cut('mitm.exe failed')
    if out[1] != 'complete':
        raise Cut('too many pieces (mitm)')
    return pairs, int(out[5])


def pieces(row, classes, vals, cap=3_000_000, deadline=None, tag='x'):
    """R: (T, m) int32 codes of the tuples (c value, one column value per class) that are the spectrum of a fibre
    f in {0,+-1}^U. Class by class (join.py's subgroup-completing order), with, at every step: the box the remaining
    classes can still reach, and for every subgroup W of the dual completed at the step: the sum over the classes of W
    is |W| times a coset sum of f, so divisible by |W| and at most |U| in absolute value."""
    nU = row.nU; m = len(vals)
    pcaps = dict(J.CAPS)
    order, checks = J.plan(row, classes, [len(v) for v in vals[1:]], pcaps)
    cls_of = {}
    for i, cl in enumerate(classes):
        for mem in cl['members']:
            cls_of[mem] = i
    lo = [v.min(axis=0).astype(np.int64) for v in vals]; hi = [v.max(axis=0).astype(np.int64) for v in vals]
    P = vals[0].astype(np.int64); C = np.arange(len(vals[0]), dtype=np.int32)[:, None]
    cols = [0]; nodes = len(P)
    for pos, ci in enumerate(order):
        # meet in the middle for the tail: when the product of the remaining alphabets is small, list all their sums
        # (side B) and match them against the partial sums (side A) coordinate by coordinate (mitm.exe)
        tail = [j + 1 for j in order[pos:]]
        prod = 1
        for j in tail:
            prod *= len(vals[j])
        mb = min(MITM_B, 24_000_000 // nU)             # memory: side B is prod x nU int64
        if len(tail) >= 2 and prod <= mb and prod * len(P) > 4 * mb:
            SB = np.zeros((1, nU), dtype=np.int64); CB = np.zeros((1, 0), dtype=np.int32)
            for j in tail:
                aj = vals[j].astype(np.int64)
                SB = (SB[:, None, :] + aj[None, :, :]).reshape(-1, nU)
                CB = np.concatenate([np.repeat(CB, len(aj), axis=0),
                                     np.tile(np.arange(len(aj), dtype=np.int32), len(CB))[:, None]], axis=1)
            pairs, steps_ = mitm(P, SB, nU, cap, tag)
            nodes += steps_
            R = np.zeros((len(pairs), m), dtype=np.int32)
            R[:, cols] = C[pairs[:, 0]]
            R[:, tail] = CB[pairs[:, 1]]
            if os.environ.get('PJ_DEBUG'):
                print('  pieces mitm at step', pos + 1, 'A', len(P), 'B', len(SB), '->', len(R), flush=True)
            return R, nodes
        vi = ci + 1; a = vals[vi].astype(np.int64)
        rest = [j + 1 for j in order[pos + 1:]]
        rlo = sum((lo[j] for j in rest), np.zeros(nU, dtype=np.int64)); rhi = sum((hi[j] for j in rest), np.zeros(nU, dtype=np.int64))
        # lattice test: the remaining classes add q0 + (the lattice of differences of their column values), and the
        # total must vanish mod |U|: (Q + q0) must lie in that lattice mod |U| (checked on a basis of its annihilator)
        dualT, q0 = None, np.zeros(nU, dtype=np.int64)
        if rest:
            gens = []
            for j in rest:
                q0 = q0 + vals[j][0].astype(np.int64)
                dj = (vals[j][1:].astype(np.int64) - vals[j][0].astype(np.int64)) % nU
                if len(dj):
                    gens.append(np.unique(dj, axis=0))
            if gens:
                T_ = L.spec.hnf_mod(np.concatenate(gens), nU)
                dualT = L.spec.dual_basis(T_, nU).T % nU
            else:
                dualT = np.eye(nU, dtype=np.int64)
        tests = []
        for W in checks[pos]:
            if len(W) == nU:
                continue
            inW = sorted({cls_of[x] + 1 for x in W if x != 0})
            tests.append((len(W), inW))
        newP, newC = [], []
        step = max(1, (16_000_000 // nU) // max(1, len(a)))
        colpos = {c: k for k, c in enumerate(cols)}
        for st in range(0, len(P), step):
            if deadline and time.time() > deadline:
                raise Cut('piece list: time')
            Q = (P[st:st + step, None, :] + a[None, :, :]).reshape(-1, nU)
            cc = np.concatenate([np.repeat(C[st:st + step], len(a), axis=0),
                                 np.tile(np.arange(len(a), dtype=np.int32), len(P[st:st + step]))[:, None]], axis=1)
            nodes += len(Q)
            L_, H_ = Q + rlo, Q + rhi
            ok = (((L_ <= 0) & (H_ >= 0)) | ((L_ <= nU) & (H_ >= nU)) | ((L_ <= -nU) & (H_ >= -nU))).all(axis=1)
            Q, cc = Q[ok], cc[ok]
            if dualT is not None and len(Q):
                ok = ((((Q + q0) % nU) @ dualT) % nU == 0).all(axis=1)
                Q, cc = Q[ok], cc[ok]
            for wsz, inW in tests:
                if not len(Q):
                    break
                PW = vals[0].astype(np.int64)[cc[:, 0]]
                for j in inW:
                    PW = PW + (a[cc[:, -1]] if j == vi else vals[j].astype(np.int64)[cc[:, colpos[j]]])
                ok = ((PW % wsz == 0) & (np.abs(PW) <= nU)).all(axis=1)
                Q, cc = Q[ok], cc[ok]
            if len(Q):
                newP.append(Q); newC.append(cc)
        cols.append(vi)
        if not newP:
            return np.zeros((0, m), dtype=np.int32), nodes
        P = np.concatenate(newP); C = np.concatenate(newC)
        if os.environ.get('PJ_DEBUG'):
            print('  pieces step', pos + 1, 'of', len(order), 'class', ci, 'alphabet', len(a), '->', len(P), 'nodes', nodes, flush=True)
        if len(P) > min(cap, 24_000_000 // nU):
            raise Cut('piece list too long at class %d of %d (%d)' % (pos + 1, len(order), len(P)))
    assert (np.isin(P, (0, nU, -nU))).all()
    R = np.zeros((len(P), m), dtype=np.int32)
    R[:, cols] = C
    return R, nodes


def trie(R, order, asz):
    """tables[d][node, code] -> node at depth d + 1 (or -1); depth 0 has the single root 0."""
    node = np.zeros(len(R), dtype=np.int64)
    tables, counts = [], [1]
    for d, i in enumerate(order):
        key = node * asz[i] + R[:, i].astype(np.int64)
        uk, inv = np.unique(key, return_inverse=True)
        tab = np.full((counts[-1], asz[i]), -1, dtype=np.int32)
        tab[uk // asz[i], uk % asz[i]] = np.arange(len(uk), dtype=np.int32)
        tables.append(tab); counts.append(len(uk)); node = inv.astype(np.int64)
    return tables, counts


def translate_codes(vals, addU):
    """perm[x0][code] = code of the column value translated by x0 (value(x) -> value(x + x0)); -1 if outside."""
    idx = {v.tobytes(): i for i, v in enumerate(vals)}
    nU = vals.shape[1]
    return np.array([[idx.get(np.ascontiguousarray(v[addU[x0]]).tobytes(), -1) for v in vals] for x0 in range(nU)],
                    dtype=np.int64)


def decide(inv, k, lam, list_sec=20.0, join_sec=60.0, all_solutions=False, sym=True, caps=None):
    caps = caps or {}
    t0 = time.time()
    row, st, info, steps = L.get(inv, k, lam, list_sec)
    res = dict(U=info.get('U'), V=info.get('V'), n=info.get('n'), contr=info.get('contr'), ch=info.get('ch'),
               list_sec=round(time.time() - t0, 2))
    if st.startswith('none'):
        res.update(status='none', reason=st); return res
    if st != 'ok':
        res.update(status='undecided', reason=st); return res
    res.update(decide_lists(row, info, steps, join_sec, all_solutions=all_solutions, sym=sym, caps=caps))
    return res


def decide_lists(row, info, steps, join_sec=60.0, all_solutions=False, sym=True, caps=None):
    """The piece join on complete lists (steps[0] the contraction, steps[i] the classes in info['classes'] order)."""
    caps = caps or {}
    res = {}
    nU, nV = row.nU, row.nV
    t1 = time.time()
    vals, codes = zip(*[alphabet(E) for E in steps])
    asz = [len(v) for v in vals]
    res['alphabets'] = asz
    try:
        R, fnodes = pieces(row, info['classes'], list(vals), cap=caps.get('pieces', 3_000_000),
                           deadline=time.time() + caps.get('piece_sec', 60), tag=caps.get('tag', 'x'))
        res['piece_nodes'] = fnodes
    except (Cut, MemoryError) as e:
        res.update(status='undecided', reason='pieces: ' + str(e)); return res
    res['pieces'] = len(R); res['piece_sec'] = round(time.time() - t1, 2)
    if len(R) == 0:
        res.update(status='none', reason='no piece at all'); return res
    # keep the list entries all of whose columns occur in some piece, and the pieces whose values occur (fixpoint)
    m = len(steps)
    codes = [c.copy() for c in codes]; keep = [np.arange(len(c)) for c in codes]
    while True:
        changed = False
        for i in range(m):
            used = np.zeros(asz[i], dtype=bool); used[np.unique(R[:, i])] = True
            ok = used[codes[i]].all(axis=1)
            if not ok.all():
                codes[i] = codes[i][ok]; keep[i] = keep[i][ok]; changed = True
                if len(codes[i]) == 0:
                    res.update(status='none', reason='piece filter empties the list of class %d' % i,
                               sizes=[len(c) for c in codes]); return res
            occ = np.zeros(asz[i], dtype=bool); occ[np.unique(codes[i])] = True
            okR = occ[R[:, i]]
            if not okR.all():
                R = R[okR]; changed = True
        if not changed:
            break
    res['sizes'] = [len(c) for c in codes]; res['pieces_used'] = len(R)
    order = [0] + sorted(range(1, m), key=lambda i: (len(codes[i]), i))
    tables, counts = trie(R, order, asz)
    res['trie'] = counts
    # symmetry: translations of U (the contraction does not see them); one class at a time along the stabiliser chain
    cand = [np.arange(len(codes[i])) for i in range(m)]
    if sym:
        stab = list(range(nU)); classes = info['classes']
        for i in order[1:]:
            if len(stab) <= 1:
                break
            perm = translate_codes(vals[i], row.addU)
            c = codes[i]
            canon = np.ones(len(c), dtype=bool); closed = True
            for x0 in stab[1:]:
                tc = perm[x0][c]
                if (tc < 0).any():
                    closed = False; break
                diff = c != tc
                first = np.where(diff.any(axis=1), diff.argmax(axis=1), -1)
                rows_ = np.nonzero(first >= 0)[0]
                less = np.ones(len(c), dtype=bool)
                less[rows_] = c[rows_, first[rows_]] < tc[rows_, first[rows_]]
                canon &= less
            if not closed:
                break
            cand[i] = np.nonzero(canon)[0]
            ex = classes[i - 1]['ex']
            stab = [x0 for x0 in stab if ex[x0] == 0]
    res['cands'] = [len(cand[i]) for i in order]
    if caps.get('engine', 'gac') == 'trie':
        deadline = time.time() + join_sec
        nodes = [0]; sols = []

        def rec(d, node, sel):
            if time.time() > deadline:
                raise Cut('join time')
            if d == m:
                sols.append(list(sel)); return not all_solutions
            i = order[d]
            cs = cand[i]
            nxt = tables[d][node[None, :], codes[i][cs]]
            ok = (nxt >= 0).all(axis=1)
            idx = np.nonzero(ok)[0]
            nodes[0] += len(idx)
            for j in idx:
                sel.append((i, int(cs[j])))
                if rec(d + 1, nxt[j], sel):
                    return True
                sel.pop()
            return False
        try:
            rec(0, np.zeros(nV, dtype=np.int64), [])
            complete = True
        except Cut:
            complete = False
    else:
        # constraint solver (gac.exe): arc consistency on every column after each choice
        import subprocess
        path = os.path.join(HERE, 'tmp', 'gac_%s_%d.bin' % (caps.get('tag', 'x'), os.getpid()))
        os.makedirs(os.path.dirname(path), exist_ok=True)
        parts = [np.array([m, nV, len(R), int(join_sec * 1000), caps.get('knodes', 2_000_000), int(all_solutions)], dtype='<i4'),
                 np.array(asz, dtype='<i4'), np.ascontiguousarray(R, dtype='<i4').ravel()]
        for i in range(m):
            parts.append(np.array([len(codes[i])], dtype='<i4')); parts.append(np.ascontiguousarray(codes[i], dtype='<i4').ravel())
        for i in range(m):
            if len(cand[i]) == len(codes[i]):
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
            res.update(status='undecided', reason='gac.exe failed'); return res
        nodes = [int(h[3])]
        sols = [[(i, int(x)) for i, x in enumerate(l.split()[1:])] for l in out[1:] if l.startswith('sol')]
        res['gac'] = h[1]; res['nsol_total'] = int(h[5])
        complete = h[1] in ('sat', 'unsat') if all_solutions else h[1] != 'cut'
        if h[1] == 'cut':
            complete = False
    res['nodes'] = nodes[0]; res['join_sec'] = round(time.time() - t1, 2)
    if sols:
        sets = []
        for sel in (sols if all_solutions else sols[:1]):
            P = np.zeros((nU, nV), dtype=np.int64)
            for i, j in sel:
                P += steps[i][keep[i][j]]
            assert (P % nU == 0).all()
            Dg = row.to_G(P // nU)
            if len(sets) < 3:
                assert J.verify_sds(row, Dg), 'piece join produced a non-SDS'
            sets.append(J.digits(Dg))
        res.update(status='exists', reason='set found and verified', set=sets[0], nsol=len(sols))
        if all_solutions:
            res['complete'] = complete
    elif complete:
        res.update(status='none', reason='piece join empty')
    else:
        res.update(status='undecided', reason='piece join cut')
    return res


if __name__ == '__main__':
    inv, k, lam = J.parse_key(sys.argv[1])
    r = decide(inv, k, lam, float(sys.argv[2]) if len(sys.argv) > 2 else 20.0,
               float(sys.argv[3]) if len(sys.argv) > 3 else 60.0,
               all_solutions='--all' in sys.argv, sym='--nosym' not in sys.argv)
    print(json.dumps(r, default=str))
