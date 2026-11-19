"""Check (3): plug every known rigid set into F3's own integer program (blockmilp.build, USE_B = True, PUSH = 1) and check
every row.  Class choices are read off exactly: the projection of |U| f_c onto class C is sum_y f_c(y) c_d(l(y) - l(x))."""
import sys, os, json, itertools, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
F3 = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'ideator', '2026-11-17-deeper', 'F3-classify'))
sys.path.insert(0, F3)
import blockmilp, fibre, drv
blockmilp.USE_B = True; blockmilp.PUSH = int(os.environ.get('PUSH', '1'))

def check(v, k, lam, fac, s):
    r = fibre.Row(v, k, lam, fac)
    if not r.ok or not r.rigid: return 'na'
    D = np.array([1 if c == '+' else -1 if c == '-' else 0 for c in s], dtype=np.int64)
    if D.sum() < 0: D = -D
    D = D.reshape(fac)
    els = list(itertools.product(*[range(a) for a in r.aU])); uidx = {x: i for i, x in enumerate(els)}
    vels = list(itertools.product(*[range(a) for a in r.aV])); vidx = {x: i for i, x in enumerate(vels)}
    f = np.zeros((r.oV, r.oU), dtype=np.int64)
    for x in itertools.product(*[range(a) for a in fac]):
        f[vidx[tuple(a % b for a, b in zip(x, r.aV))], uidx[tuple(a % b for a, b in zip(x, r.aU))]] = D[x]
    t = f.sum(axis=1)
    out = []
    for tau, dlt in r.taus:
        sp = [c for c in range(r.oV) if t[c] == tau + dlt * r.m and all(t[e] == tau for e in range(r.oV) if e != c)]
        if not sp: out.append(f'tau={tau}: sums do not match'); continue
        B = blockmilp.build(r, tau, dlt)
        if B is None: out.append(f'tau={tau}: build None (real set exists!)'); continue
        cls, lev, ram, ys = B['cls'], B['lev'], B['ram'], B['ys']
        yidx = {y: j for j, y in enumerate(ys)}
        kc = np.abs(f).sum(axis=1)
        c0 = sp[0]; plain = sorted([c for c in range(r.oV) if c != c0], key=lambda c: -kc[c])
        lab = {c0: 0}; lab.update({c: i + 1 for i, c in enumerate(plain)})
        res = None
        Ms = [np.array(ram[d])[(lev[ci][None, :] - lev[ci][:, None]) % d] for ci, (chi, d) in enumerate(cls)]
        for x0 in els:
            sh = uidx[x0]
            # translated fibres f'(x) = f(x + x0)
            perm = [uidx[tuple((a + b) % q for a, b, q in zip(x, x0, r.aU))] for x in els]
            g = f[:, perm]
            choice = []; bad = False
            for ci, (chi, d) in enumerate(cls):
                tab = np.array(ram[d]); L = lev[ci]; M = Ms[ci]   # M[x, y] = c_d(l(y) - l(x))
                hit = []
                for c in range(r.oV):
                    proj = M @ g[c]
                    if not proj.any(): continue
                    for e in (1, -1):
                        for u in range(d):
                            if np.array_equal(proj, r.m * e * tab[(L - u) % d]): hit.append((c, e, u))
                    if not hit: return f'class {ci}: projection not m*root (structure fails)'
                sel = [h for h in hit if (ci, lab[h[0]], h[1], h[2]) in yidx]
                if len(set(h[0] for h in hit)) != 1: return f'class {ci}: on {len(hit)} fibres'
                if not sel: bad = True; break
                choice.append(yidx[(ci, lab[sel[0][0]], sel[0][1], sel[0][2])])
            if bad: continue
            ny, npt, nw = B['ny'], B['npt'], B['nw']
            x = np.zeros(ny + 2 * npt + nw)
            x[choice] = 1
            for c in range(r.oV):
                for i in range(r.oU):
                    if g[c, i] == 1: x[ny + lab[c] * r.oU + i] = 1
                    if g[c, i] == -1: x[ny + npt + lab[c] * r.oU + i] = 1
            A = B['A'].tocsr(); lo, hi = B['lo'], B['hi']; wb = B['wb']
            ncol0 = ny + 2 * npt
            Ans = A[:, :ncol0] @ x[:ncol0]; As = A[:, ncol0:]
            fails = []
            for i in range(A.shape[0]):
                row = As.getrow(i)
                if row.nnz == 0:
                    if not (lo[i] - 1e-9 <= Ans[i] <= hi[i] + 1e-9): fails.append(i)
                else:
                    j = row.indices[0]; a = row.data[0]; w = (lo[i] - Ans[i]) / a
                    if abs(w - round(w)) > 1e-9 or abs(w) > wb[j] + 1e-9: fails.append(i)
            res = f'tau={tau}: x0={x0} rows {A.shape[0]} slacks {nw} fails {len(fails)} first {fails[:5]}'
            break
        out.append(res or f'tau={tau}: no translation with basis shifts 0 (model misses the set)')
    return ' | '.join(out)

if __name__ == '__main__':
    outf = sys.argv[1]
    S = drv.known_sets()
    done = set()
    if os.path.exists(outf): done = {json.loads(l)['id'] for l in open(outf)}
    for id_, (v, k, lam, fac, s) in sorted(S.items()):
        if id_ in done or drv.params(v, k, lam, fac) is None: continue
        res = check(v, k, lam, fac, s)
        open(outf, 'a').write(json.dumps(dict(id=id_, key=f'SDS({v},{k},{lam},{fac})', res=res)) + '\n')
        print(id_, v, k, lam, fac, res, flush=True)
