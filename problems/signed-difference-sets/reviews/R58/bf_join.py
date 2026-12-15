"""Independent piece table and join for small U (own code; only the channel/contraction lists come from the engine copy).
Pieces: every fibre f in {0,+-1}^U (brute force, chunks), its columns c(f) = sum f and E_i(f) = K_i^T f with
K_i[y][x] = sum over the class of chi(y - x) (own character table); a piece = tuple of alphabet codes, all components in the
alphabets. Join: DFS on entries (no symmetry, no support patterns), per column the alive pieces (simple tabular reduction).
Also compares the piece set with the engine's (pj2.pieces_q, mod = bound = |U|). Usage: bf_join.py <key> [list_sec] [join_sec]"""
import sys, os, re, math, time, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'eng_copy'))
import pj2
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
def own_kernels(uinv, classes_members):
    els = list(itertools.product(*[range(a) for a in uinv])); E = math.lcm(*uinv)
    pair = np.array([[sum(c * x * (E // a) for c, x, a in zip(ch, el, uinv)) % E for el in els] for ch in els])
    Ks = []
    for mem in classes_members:
        A = np.exp(2j * np.pi * pair[mem] / E)                  # (|class|, nU): chi(x)
        K = (A.T @ A.conj()).real                                # K[y][x] = sum chi(y) conj chi(x) = sum chi(y - x)
        Ki = np.rint(K).astype(np.int64); assert np.abs(K - Ki).max() < 1e-6; Ks.append(Ki)
    return Ks
def main(key, list_sec=30.0, join_sec=600.0):
    v, k, lam, inv = KEY.fullmatch(key).groups(); k, lam = int(k), int(lam); inv = [int(a) for a in inv.split(',')]
    t0 = time.time()
    row, st, info, steps = pj2.get_lists(inv, k, lam, list_sec)
    rep = dict(key=key, lists=st)
    if st != 'ok': return rep
    nU, nV = row.nU, row.nV; m = len(steps)
    # own classes: orbits of the Galois action on the dual (checked equal to the engine's member sets)
    els = list(itertools.product(*[range(a) for a in row.uinv])); E = math.lcm(*row.uinv); idx = {e: i for i, e in enumerate(els)}
    seen, mine = set(), []
    for i, c in enumerate(els):
        if i == 0 or i in seen: continue
        orb = sorted({idx[tuple(j * a % mm for a, mm in zip(c, row.uinv))] for j in range(1, E + 1) if math.gcd(j, E) == 1})
        seen.update(orb); mine.append(orb)
    eng = [sorted(cl['members']) for cl in info['classes']]
    rep['classes_equal'] = sorted(mine) == sorted(eng)
    Ks = own_kernels(row.uinv, eng)
    # alphabets and codes (own)
    alph, codes = [], []
    for E_ in steps:
        cols = E_.transpose(0, 2, 1).reshape(-1, nU)
        u_, inv_ = np.unique(cols, axis=0, return_inverse=True)
        alph.append(u_); codes.append(inv_.reshape(len(E_), nV))
    look = [{r.tobytes(): j for j, r in enumerate(np.ascontiguousarray(a, dtype=np.int64))} for a in alph]
    # brute force over fibres
    pieces = set(); chunk = 3 ** 12
    digits = np.array(list(itertools.product((0, 1, -1), repeat=min(nU, 12))), dtype=np.int64)
    hi_n = nU - min(nU, 12)
    for hi in itertools.product((0, 1, -1), repeat=hi_n):
        F = np.concatenate([np.repeat(np.array(hi, dtype=np.int64)[None, :], len(digits), axis=0), digits], axis=1) if hi_n else digits
        keep = np.ones(len(F), dtype=bool); comp = []
        c = F.sum(axis=1)
        ok0 = np.isin(c, alph[0][:, 0]); keep &= ok0
        for i, K in enumerate(Ks):
            Fi = F[keep]
            Ei = Fi @ K                                          # E(x) = sum_y f(y) K[y][x]
            a = np.ascontiguousarray(alph[i + 1], dtype=np.int64)
            # membership by hashing rows
            Ei = np.ascontiguousarray(Ei)
            mem = np.array([look[i + 1].get(r.tobytes(), -1) for r in Ei], dtype=np.int64) if len(Ei) else np.zeros(0, dtype=np.int64)
            sub = np.nonzero(keep)[0]; keep[sub[mem < 0]] = False
            comp.append((sub, mem))
        S = np.nonzero(keep)[0]
        if len(S):
            tup = np.zeros((len(S), m), dtype=np.int64)
            tup[:, 0] = [look[0][np.full(nU, cc, dtype=np.int64).tobytes()] for cc in c[S]]
            for i, (sub, mem) in enumerate(comp):
                pos = np.searchsorted(sub, S); tup[:, i + 1] = mem[pos]
            for t in map(tuple, tup.tolist()): pieces.add(t)
    rep['bf_pieces'] = len(pieces); rep['bf_sec'] = round(time.time() - t0, 1)
    # engine's piece set (same alphabets order: np.unique in both) for comparison
    try:
        R, _ = pj2.pieces_q(row, info['classes'], [a.astype(np.int32) for a in alph], nU, nU, deadline=time.time() + 120, tag='bf')
        er = set(map(tuple, R.tolist())); rep['engine_pieces'] = len(er); rep['piece_sets_equal'] = er == pieces
    except Exception as e: rep['engine_pieces'] = 'cut ' + str(e)[:60]
    # own join
    P = np.array(sorted(pieces), dtype=np.int64).reshape(-1, m)
    dom = [np.arange(len(c)) for c in codes]
    deadline = time.time() + join_sec; nodes = [0]
    def prop(dom):
        alive = np.ones((nV, len(P)), dtype=bool)
        while True:
            ch = False
            for i in range(m):
                pres = np.zeros((nV, len(alph[i])), dtype=bool)
                pres[np.repeat(np.arange(nV)[None, :], len(dom[i]), axis=0), codes[i][dom[i]]] = True
                alive &= pres[:, P[:, i]]
            if not alive.any(axis=1).all(): return None
            for i in range(m):
                sup = np.zeros((nV, len(alph[i])), dtype=bool)
                hh, tt = np.nonzero(alive); sup[hh, P[tt, i]] = True
                ok = sup[np.arange(nV)[None, :], codes[i][dom[i]]].all(axis=1)
                if not ok.all():
                    dom[i] = dom[i][ok]; ch = True
                    if len(dom[i]) == 0: return None
            if not ch: return dom
    sols = []
    def rec(dom):
        nodes[0] += 1
        if time.time() > deadline: raise TimeoutError
        dom = prop([d.copy() for d in dom])
        if dom is None: return False
        free = [i for i in range(m) if len(dom[i]) > 1]
        if not free: sols.append([int(d[0]) for d in dom]); return True
        i = min(free, key=lambda i: len(dom[i]))
        for e in dom[i]:
            d2 = list(dom); d2[i] = np.array([e])
            if rec(d2): return True
        return False
    try:
        rep['own_join'] = 'sat' if rec(dom) else 'unsat'
    except TimeoutError: rep['own_join'] = 'cut'
    rep['own_nodes'] = nodes[0]; rep['sec'] = round(time.time() - t0, 1)
    if sols:   # exact check of the solution as an SDS on U x V (own code, all shifts)
        Dm = sum(steps[i][j] for i, j in enumerate(sols[0])) // nU
        rep['own_solution_is_sds'] = bool(check_uv(Dm, row, k, lam))
    return rep
def check_uv(Dm, row, k, lam):
    nU, nV = Dm.shape
    if (np.abs(Dm) > 1).any() or np.abs(Dm).sum() != k: return False
    for a in range(nU):
        for b in range(nV):
            s = int((Dm * Dm[row.addU[a]][:, row.addV[b]]).sum())
            if s != (k if a == 0 and b == 0 else lam): return False
    return True
if __name__ == '__main__':
    print(json.dumps(main(sys.argv[1], *(float(x) for x in sys.argv[2:])), default=str))
