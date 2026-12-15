"""Piece join with support patterns (structure round, 2026-11-15), on top of pj.py / pj2.py.
Two levels. Abstract: every channel entry is replaced by its zero pattern over V (which columns are nonzero), every
piece by (c value, which classes are nonzero); all solutions of that small problem are listed. Refined: per abstract
solution, the full join on the entries with exactly those zero patterns. No abstract solution, or none that refines:
`none`. Falls back to the direct search when the patterns do not shrink the lists."""
import os, sys, time, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import pj, pj2
L = pj.L; J = pj.J; Cut = pj.Cut
GAC_ALL = os.path.join(HERE, 'gac6.exe')


def symmetry_cands(row, info, vals, codes, order):
    """One representative per orbit of the translations of U, class by class along the stabiliser chain (as pj.py)."""
    m = len(codes); nU = row.nU
    cand = [np.arange(len(codes[i])) for i in range(m)]
    stab = list(range(nU)); classes = info['classes']
    for i in order[1:]:
        if len(stab) <= 1:
            break
        perm = pj.translate_codes(vals[i], row.addU)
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
    return cand


def decide_lists(row, info, steps, join_sec=60.0, sym=True, caps=None):
    caps = caps or {}
    tag = caps.get('tag', 'x')
    res = {}
    nU, nV = row.nU, row.nV
    t1 = time.time(); deadline = t1 + join_sec
    vals, codes = zip(*[pj.alphabet(E) for E in steps])
    asz = [len(v) for v in vals]
    res['alphabets'] = asz
    try:
        R, fnodes = pj2.pieces_q(row, info['classes'], list(vals), nU, nU, deadline=deadline, tag=tag)
    except (Cut, MemoryError) as e:
        res.update(status='undecided', reason='pieces: ' + str(e)); return res
    res['pieces'] = len(R); res['piece_sec'] = round(time.time() - t1, 2)
    if len(R) == 0:
        res.update(status='none', reason='no piece at all'); return res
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
                    res.update(status='none', reason='piece filter empties the list of class %d' % i); return res
            occ = np.zeros(asz[i], dtype=bool); occ[np.unique(codes[i])] = True
            okR = occ[R[:, i]]
            if not okR.all():
                R = R[okR]; changed = True
        if not changed:
            break
    res['sizes'] = [len(c) for c in codes]; res['pieces_used'] = len(R)
    order = [0] + sorted(range(1, m), key=lambda i: (len(codes[i]), i))
    cand = symmetry_cands(row, info, vals, codes, order) if sym else [np.arange(len(c)) for c in codes]
    res['cands'] = [len(c) for c in cand]

    def finish(sel):
        P = np.zeros((nU, nV), dtype=np.int64)
        for i, j in enumerate(sel):
            P += steps[i][keep[i][j]]
        assert (P % nU == 0).all()
        Dg = row.to_G(P // nU)
        assert J.verify_sds(row, Dg), 'piece join produced a non-SDS'
        res.update(status='exists', reason='set found and verified', set=J.digits(Dg))
        return res

    # ---- abstract level: zero patterns
    zero = [-1] + [next((a for a in range(asz[i]) if not vals[i][a].any()), -1) for i in range(1, m)]
    use_abs = any(z >= 0 for z in zero[1:]) and not caps.get('no_abs')
    if use_abs:
        ab_codes = [codes[0]]; inv = [np.arange(len(codes[0]))]; ab_asz = [asz[0]]
        for i in range(1, m):
            pat = (codes[i] != zero[i]).astype(np.int32)
            sup, iv = np.unique(pat, axis=0, return_inverse=True)
            ab_codes.append(sup.astype(np.int32)); inv.append(iv.reshape(-1)); ab_asz.append(2)
        res['supports'] = [len(c) for c in ab_codes]
        shrink = sum(len(c) for c in ab_codes[1:]) < 0.5 * sum(len(c) for c in codes[1:])
        if shrink:
            Rab = np.unique(np.concatenate([R[:, :1]] + [(R[:, i:i + 1] != zero[i]).astype(np.int32) for i in range(1, m)],
                                           axis=1), axis=0)
            res['abs_pieces'] = len(Rab)
            old = pj2.GAC; pj2.GAC = GAC_ALL
            try:
                st, an, asols = pj2.solve(Rab, ab_codes, ab_asz, nV, max(1.0, min(join_sec * 0.4, deadline - time.time())),
                                          tag, all_solutions=True)
            finally:
                pj2.GAC = old
            res['abs'] = (st, an, len(asols))
            if st == 'unsat':
                res.update(status='none', reason='support patterns: no solution'); return res
            if st == 'sat' and len(asols) < 100000:
                cut = False; rn = 0
                for sol in asols:
                    rc = [np.array([sol[0]])]
                    ok = True
                    for i in range(1, m):
                        ci = cand[i][inv[i][cand[i]] == sol[i]]
                        if len(ci) == 0:
                            ok = False; break
                        rc.append(ci)
                    if not ok:
                        continue
                    left = deadline - time.time()
                    if left < 0.5:
                        cut = True; break
                    st2, n2, sols2 = pj2.solve(R, codes, asz, nV, left, tag, cand=rc)
                    rn += n2
                    if st2 == 'sat':
                        res['nodes'] = rn
                        return finish(sols2[0])
                    if st2 != 'unsat':
                        cut = True; break
                res['nodes'] = rn
                if not cut:
                    res.update(status='none', reason='support patterns: %d solutions, none refines' % len(asols)); return res
                res.update(status='undecided', reason='piece join cut (refinement)'); return res
    # ---- direct search
    left = max(1.0, deadline - time.time())
    st, n, sols = pj2.solve(R, codes, asz, nV, left, tag, cand=cand)
    res['nodes'] = n; res['gac'] = st
    if st == 'sat':
        return finish(sols[0])
    if st == 'unsat':
        res.update(status='none', reason='piece join empty'); return res
    res.update(status='undecided', reason='piece join cut'); return res


def decide(inv, k, lam, list_sec=20.0, join_sec=60.0, caps=None):
    caps = caps or {}
    t0 = time.time()
    row, st, info, steps = pj2.get_lists(inv, k, lam, list_sec)
    res = dict(U=info.get('U'), V=info.get('V'), n=info.get('n'), contr=info.get('contr'), ch=info.get('ch'),
               list_sec=round(time.time() - t0, 2))
    if st.startswith('none'):
        res.update(status='none', reason=st); return res
    if st not in ('ok', 'partial'):
        res.update(status='undecided', reason=st); return res
    classes = info['classes']
    have = [s is not None for s in steps[1:]]
    res['lists'] = '%d of %d' % (sum(have), len(have))
    full_reason = 'lists cut'
    if st == 'ok':
        r = decide_lists(row, info, steps, join_sec, caps=caps)
        res.update({a: b for a, b in r.items() if a not in ('status', 'reason')})
        if r['status'] != 'undecided':
            res.update(status=r['status'], reason=r['reason']); return res
        full_reason = r['reason']
    res['full'] = full_reason
    deadline = time.time() + join_sec
    tried = []
    subs = pj2.subgroups(row, classes, have, max_order=row.nU - 1 if st == 'ok' else None)
    sig_count = {}
    for W, inW in subs:
        if time.time() > deadline - 1:
            break
        sig = (len(W), tuple(sorted(classes[i]['u'] for i in inW)), tuple(sorted(len(steps[i + 1]) for i in inW)))
        if sig_count.get(sig, 0) >= 2:
            continue
        sig_count[sig] = sig_count.get(sig, 0) + 1
        out = pj2.qjoin(row, info, steps, W, inW, join_sec / 2, deadline, caps.get('tag', 'x'), tried)
        if out == 'unsat':
            res['quot'] = tried
            res.update(status='none', reason='quotient piece join empty (subgroup of order %d of the dual of U, %d classes)'
                       % (len(W), len(inW)))
            return res
    res['quot'] = tried
    res.update(status='undecided', reason=full_reason + '; quotient joins: '
               + (', '.join(sorted({t['out'][:10] for t in tried})) or 'none tried'))
    return res


if __name__ == '__main__':
    inv, k, lam = J.parse_key(sys.argv[1])
    r = decide(inv, k, lam, float(sys.argv[2]) if len(sys.argv) > 2 else 20.0, float(sys.argv[3]) if len(sys.argv) > 3 else 60.0,
               caps=dict(no_abs='--noabs' in sys.argv))
    print(json.dumps({a: b for a, b in r.items() if a != 'quot'}, default=str))
