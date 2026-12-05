"""Known-set injection control (own driver around a copy of the structure engine in eng_copy/).
For a row with a known set D: compute D's contraction and class columns E_i(x, h) = sum_y D(y, h) sum_{chi in class} chi(y - x)
(own code), after the normalisations the engine assumes (sign s > 0, V-translate with M-fixed contraction). Check that
(a) each is an entry of the engine's list, (b) every column tuple is a piece of S1's table (pj2.pieces_q, mod = bound = |U|),
(c) D's tuples lie in every S3 quotient table (pj4's subgroup choice), (d) some U-translate of D survives the symmetry
candidates, (e) gac2/gac7 with D's entries as the only domain values answer sat. Usage: inject.py <key> <digits> [list_sec]"""
import sys, os, re, math, time, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'eng_copy'))
import pj, pj2, pj3, pj4
J = pj.J
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
def main(key, digits, list_sec=30.0, do_pieces=True):
    v, k, lam, inv = KEY.fullmatch(key).groups(); k, lam = int(k), int(lam); inv = [int(a) for a in inv.split(',')]
    rep = dict(key=key)
    row, st, info, steps = pj2.get_lists(inv, k, lam, list_sec)
    rep['lists'] = st; rep['ch'] = info.get('ch'); rep['contr'] = info.get('contr')
    if steps is None: return rep
    nU, nV = row.nU, row.nV
    # flat G index of (x, h) through the engine's to_G (a bijection; checked below to be a homomorphism on D's checks)
    idx = row.to_G(np.arange(nU * nV).reshape(nU, nV)).astype(np.int64)   # idx[g] = x*nV + h
    pos = np.empty(nU * nV, dtype=np.int64); pos[idx] = np.arange(row.v)
    Df = np.array([{'+': 1, '-': -1, '0': 0}[c] for c in digits], dtype=np.int64)
    D = Df[pos].reshape(nU, nV)
    if D.sum() < 0: D = -D
    M = set(row.units())
    for q in J.prime_factors(row.n): M &= J.generated(q, row.expV)
    good_g = []
    for g in range(nV):
        Dg = D[:, row.addV[g]]                   # h -> D(x, h + g)
        c = Dg.sum(axis=0)
        if all((c[row.mulV(t)] == c).all() for t in M): good_g.append(g)
    rep['Vtranslates_Mfixed'] = len(good_g)
    if not good_g: rep['verdict'] = 'NO M-fixed translate (C10 contradicted?)'; return rep
    classes = info['classes']
    CH = np.exp(2j * np.pi * row.pair / row.expU)
    best = None
    for g in good_g:
        Dg = D[:, row.addV[g]]
        cols = [np.repeat(Dg.sum(axis=0)[None, :], nU, axis=0)]
        for cl in classes:
            Mm = CH[cl['members']]; K = np.rint((Mm.T @ Mm.conj()).real).astype(np.int64)   # K[y][x]
            cols.append(K.T @ Dg)                                                        # E(x,h) = sum_y K[y][x] D(y,h)
        assert (sum(cols) == nU * Dg).all()
        found = []
        for i, E in enumerate(cols):
            if steps[i] is None: found.append(None); continue
            hit = np.nonzero((steps[i] == E[None]).all(axis=(1, 2)))[0]
            found.append(int(hit[0]) if len(hit) else -1)
        if best is None or sum(f == -1 for f in found if f is not None) < sum(f == -1 for f in best[1] if f is not None):
            best = (g, found, cols)
    g, found, cols = best
    rep['entries_found'] = sum(1 for f in found if f is not None and f >= 0); rep['entries_missing'] = [i for i, f in enumerate(found) if f == -1]
    rep['classes_with_list'] = sum(1 for f in found if f is not None)
    if rep['entries_missing']: rep['verdict'] = 'LIST MISSES THE SET'; return rep
    vals, codes = zip(*[pj.alphabet(E) if E is not None else (None, None) for E in steps])
    have = [s is not None for s in steps]
    # (b) S1 piece table
    if all(have) and do_pieces:
        t0 = time.time()
        try:
            R, _ = pj2.pieces_q(row, classes, list(vals), nU, nU, deadline=time.time() + 120, tag='inj')
            sel = [codes[i][found[i]] for i in range(len(steps))]               # (nV,) codes per class
            tup = np.stack(sel, axis=1)                                           # (nV, m)
            Rs = {r.tobytes() for r in np.ascontiguousarray(R)}
            miss = [h for h in range(nV) if np.ascontiguousarray(tup[h]).tobytes() not in Rs]
            rep['S1_pieces'] = len(R); rep['S1_columns_missing'] = len(miss); rep['S1_sec'] = round(time.time() - t0, 1)
            st_, n_, sols = pj2.solve(R, codes, [len(v) for v in vals], nV, 30, 'inj', cand=[np.array([f]) for f in found])
            rep['gac2_on_D'] = st_
        except Exception as e:
            rep['S1_pieces'] = 'cut: ' + str(e)[:80]
    # (c) S3 tables (pj4's choice)
    subs = pj2.subgroups(row, classes, have[1:])
    subs = [(W, inW) for W, inW in subs if len(W) <= 49 and len(inW) <= 8 and len(W) < nU]
    chosen = []
    for W, inW in subs:
        if any(W <= W2 for W2, _ in chosen): continue
        chosen.append((W, inW))
        if len(chosen) >= 40: break
    tabs, bad, ncut = [], 0, 0
    for W, inW in chosen:
        cm = J.coset_map(row, W); reps_ = [cm.index(c) for c in range(len(W))]
        scope = [0] + [i + 1 for i in inW]
        red = [np.ascontiguousarray(vals[i][:, reps_]) for i in scope]
        try: R, _ = pj2.pieces_q(row, [classes[i] for i in inW], red, len(W), nU, cap=400_000, deadline=time.time() + 20, tag='inj')
        except Exception: ncut += 1; continue
        Rs = {r.tobytes() for r in np.ascontiguousarray(R)}
        tup = np.stack([codes[i][found[i]] for i in scope], axis=1)
        if any(np.ascontiguousarray(tup[h]).tobytes() not in Rs for h in range(nV)): bad += 1
        tabs.append((scope, R))
    rep['S3_tables'] = len(tabs); rep['S3_tables_missing_D'] = bad; rep['S3_tables_cut'] = ncut
    if tabs:
        st7, _, _ = pj4.solve_multi(tabs, codes, [len(v) if v is not None else 1 for v in vals], nV, 30, 'inj', cand=[np.array([f]) for f in found])
        rep['gac7_on_D'] = st7
    # (d) symmetry: some U-translate of D (same g) has all entries in the canonical candidates
    if all(have):
        order = [0] + sorted(range(1, len(steps)), key=lambda i: (len(codes[i]), i))
        cand = pj3.symmetry_cands(row, info, vals, codes, order)
        Dg = D[:, row.addV[g]]; ok = 0
        for x0 in range(nU):
            Dt = Dg[row.addU[x0]]                    # x -> D(x + x0, h)
            fi = []
            for i, cl in enumerate([None] + classes):
                if i == 0: E = np.repeat(Dt.sum(axis=0)[None, :], nU, axis=0)
                else:
                    Mm = CH[cl['members']]; K = np.rint((Mm.T @ Mm.conj()).real).astype(np.int64); E = K.T @ Dt
                hit = np.nonzero((steps[i] == E[None]).all(axis=(1, 2)))[0]
                fi.append(int(hit[0]) if len(hit) else -1)
            if all(f >= 0 and f in set(cand[i].tolist()) for i, f in enumerate(fi)): ok += 1
        rep['U_translates_canonical'] = ok
    rep['verdict'] = 'passes'
    return rep
if __name__ == '__main__':
    print(json.dumps(main(sys.argv[1], sys.argv[2], float(sys.argv[3]) if len(sys.argv) > 3 else 30.0), default=str))
