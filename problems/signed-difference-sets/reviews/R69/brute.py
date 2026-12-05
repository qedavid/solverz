"""H98: brute force over unions of rational classes: |N| = m, chi(N) in {r, s} for every nontrivial chi.
No pruning except rows whose value is fixed by the size composition (a row of the same constraint set).
Usage: python brute.py shape(e.g. 3,3,3,9) m r s [cap]"""
import sys, itertools, math, time
import numpy as np
import pdscore as P

def run(shape, m, r, s, cap=6 * 10**8, verbose=True):
    xc, yc, A = P.char_matrix(shape)
    A = np.array(A, dtype=np.int64)            # rows chars, cols classes
    sizes = sorted({len(c) for c in xc}, reverse=True)
    groups = {z: [j for j, c in enumerate(xc) if len(c) == z] for z in sizes}
    # rows whose entries depend only on class size -> value fixed by composition
    fixed_rows = [i for i in range(len(yc)) if all(len(set(A[i, groups[z]])) == 1 for z in sizes)]
    def comps(idx, rem):
        if idx == len(sizes):
            if rem == 0: yield ()
            return
        z = sizes[idx]
        for c in range(min(len(groups[z]), rem // z) + 1):
            for rest in comps(idx + 1, rem - z * c): yield (c,) + rest
    t0 = time.time(); found = []; total = 0; skipped = 0
    for comp in comps(0, m):
        ok = True
        for i in fixed_rows:
            val = sum(cnt * A[i, groups[z][0]] for cnt, z in zip(comp, sizes) if cnt)
            if val not in (r, s): ok = False; break
        cnt_sets = math.prod(math.comb(len(groups[z]), c) for c, z in zip(comp, sizes))
        if not ok:
            skipped += cnt_sets; continue
        if cnt_sets > cap: raise SystemExit('composition %s has %d subsets > cap' % (comp, cnt_sets))
        total += cnt_sets
        # largest group (by number of combos) vectorized
        combos_per = [(z, c, math.comb(len(groups[z]), c)) for c, z in zip(comp, sizes)]
        zb = max(combos_per, key=lambda t: t[2])
        zv, cv = zb[0], zb[1]
        cols = groups[zv]
        if cv > 0:
            idx = np.array(list(itertools.combinations(range(len(cols)), cv)), dtype=np.int32)
            Bsub = A[:, cols].T                            # classes x rows
            V = np.zeros((idx.shape[0], A.shape[0]), dtype=np.int64)
            for t in range(cv): V += Bsub[idx[:, t]]
        else:
            idx = np.zeros((1, 0), dtype=np.int32); V = np.zeros((1, A.shape[0]), dtype=np.int64)
        others = [(z, c) for c, z in zip(comp, sizes) if z != zv]
        iters = [itertools.combinations(groups[z], c) for z, c in others]
        for choice in itertools.product(*iters):
            chosen = [j for part in choice for j in part]
            base = A[:, chosen].sum(axis=1) if chosen else np.zeros(A.shape[0], dtype=np.int64)
            T = V + base
            good = np.all((T == r) | (T == s), axis=1)
            for h in np.nonzero(good)[0]:
                sel = chosen + [cols[q] for q in idx[h]]
                found.append(sorted(sel))
        if verbose: print('comp', dict(zip(sizes, comp)), 'subsets', cnt_sets, 'found so far', len(found), '%.1fs' % (time.time() - t0), flush=True)
    return xc, found, total, skipped

if __name__ == '__main__':
    shape = [int(a) for a in sys.argv[1].split(',')]
    m, r, s = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    cap = int(float(sys.argv[5])) if len(sys.argv) > 5 else 6 * 10**8
    xc, found, total, skipped = run(shape, m, r, s, cap)
    v = math.prod(shape)
    # PDS parameters from eigenvalues: lam - mu = r + s, mu - k = r s
    mu = m + r * s; lam = mu + r + s
    nok = 0
    for f in found:
        N = [x for j in f for x in xc[j]]
        if P.pds_check(N, shape, m, lam, mu): nok += 1
    print('RESULT shape=%s m=%d eig=(%d,%d) PDS(%d,%d,%d,%d) checked_subsets=%d skipped_by_fixed_rows=%d found=%d direct_pds_ok=%d'
          % (shape, m, r, s, v, m, lam, mu, total, skipped, len(found), nok))
    for f in found[:3]: print('SET', [xc[j][0] for j in f])
