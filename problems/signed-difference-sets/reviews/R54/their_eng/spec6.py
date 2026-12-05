# A3 for any abelian group ("spectral tomography"): D is fixed by its character values; each value comes from the
# complete list of alpha in Z[zeta_w] with alpha conj(alpha) = n (spec4.full_solutions, no multiplier theorem).
# Depth-first search over the classes of characters, ordered so that small subgroups H of the dual complete early;
# when H completes, sum over H of psi(D) conj(psi)(h) = |H| * (sum of D over the coset h + H^perp): divisible by |H|,
# at most |G|/|H| in modulus, total support k with the right parity. Cyclic H by a hash join, the others by a test.
# Translation is fixed at the dual basis characters; the sign by s >= 0.
import sys, os, math, time, itertools, subprocess
import numpy as np
import join as J
import spec4 as S4
from join import Cut

class Found(Exception): pass
NL = chr(10)
SDFS = os.path.join(S4.HERE, 'sdfs.exe')

def all_subgroups(row, rep_idx, cap):
    """Subgroups of the dual (same index set as V) as boolean masks; None if more than cap."""
    nV = row.nV
    add = row.addV
    neg = np.zeros(nV, dtype=np.int64)
    for h in range(nV): neg[h] = int(np.nonzero(add[h] == 0)[0][0])
    shift = {g: add[neg[g]] for g in rep_idx}             # (shift_g m)[h] = m[h - g]
    def close(mask, g):
        cur = mask
        while True:
            new = cur | cur[shift[g]]
            if (new == cur).all(): return cur
            cur = new
    m0 = np.zeros(nV, dtype=bool); m0[0] = True
    subs = {m0.tobytes(): m0}
    queue = [m0]
    while queue:
        m = queue.pop()
        for g in rep_idx:
            if m[g]: continue
            new = close(m, g)
            key = new.tobytes()
            if key not in subs:
                subs[key] = new; queue.append(new)
                if len(subs) > cap: return None
    return list(subs.values())

def spectral_all(row, n, k, s, deadline, st, first_only=True, sub_cap=4000, node_cap=50_000_000):
    """Every D in {0, +-1}^G (one per translation class) with trivial character value s and all others of
    modulus^2 n, support k. Returns the list of D (arrays over row.vel)."""
    nV = row.nV
    vc = S4.VChars(row, 1)
    cls = vc.cls
    E = row.expV
    rep_idx = [row.vidx[c['a']] for c in cls]
    # order: subgroups by size; inside a subgroup by character order
    subs = all_subgroups(row, rep_idx[1:], sub_cap)
    st['subgroups'] = None if subs is None else len(subs)
    if subs is None: raise Cut('too many subgroups')
    subs.sort(key=lambda m: (int(m.sum()), m.tobytes()))
    order, placed = [], set()
    for m in subs:
        inside = sorted([ci for ci in range(len(cls)) if m[rep_idx[ci]]], key=lambda ci: (cls[ci]['w'], ci))
        for ci in inside:
            if ci not in placed: placed.add(ci); order.append(ci)
    assert len(order) == len(cls) and order[0] == 0
    pos = {ci: p for p, ci in enumerate(order)}
    C = [cls[ci] for ci in order]                         # classes in search order
    # lists
    unit = set()                                          # a basis of the dual made of prime-power characters
    for i, wi in enumerate(row.vinv):
        for pr in J.prime_factors(wi):
            pa = J.part(wi, [pr])
            a = [0] * len(row.vinv); a[i] = wi // pa; unit.add(tuple(a))
    lists, contrib, sig = [], [], []
    for p, c in enumerate(C):
        if p == 0: S = np.array([[s]], dtype=np.int64)
        else:
            S = S4.full_solutions(c['w'], n, deadline, st)
            if len(S) and c['a'] in unit:
                Mc, w = c['w'], c['w']
                mu = Mc if Mc % 2 == 0 else 2 * Mc
                Rm = [np.array(S4.root_mult(Mc, j * (mu // w)), dtype=np.int64) for j in range(1, w)]
                keep = [i for i, a in enumerate(S) if all(tuple(a) <= tuple(a @ Rj) for Rj in Rm)]
                S = S[keep]
        st.setdefault('sizes', []).append(len(S))
        if len(S) == 0: return []
        lists.append(S)
        co = np.einsum('nj,ej->ne', S, c['TR'][:, :, 0])          # (N, w): value at e in Z_w
        contrib.append(co)
        d = {}
        sg = co % c['w']
        for j in range(len(sg)): d.setdefault(sg[j].tobytes(), []).append(j)
        sig.append(d)
    # cyclic stages: the classes inside <a>, with the map e_a(h) -> e_b(h)
    subc = []
    for p, c in enumerate(C):
        ker = np.nonzero(c['e'] == 0)[0]
        rep = [int(np.nonzero(c['e'] == e)[0][0]) for e in range(c['w'])]
        subc.append([(q, c2['e'][rep]) for q, c2 in enumerate(C) if q != p and not c2['e'][ker].any()])
        assert all(q < p for q, _ in subc[-1])
    # non-cyclic subgroups, checked at the position where they complete
    PA = (np.array(row.vel, dtype=np.int64)[:, None, :] * np.array(row.vel, dtype=np.int64)[None, :, :] *
          np.array([E // a for a in row.vinv], dtype=np.int64)).sum(axis=2) % E          # PA[a, h]
    checks = [[] for _ in C]
    for m in subs:
        size = int(m.sum())
        inside = [p for p, c in enumerate(C) if m[row.vidx[c['a']]]]
        if any(C[p]['w'] == size for p in inside): continue          # cyclic
        members = np.nonzero(m)[0]
        sgn = PA[members]                                             # (|H|, nV): h -> signature
        _, first = np.unique(sgn.T, axis=0, return_index=True)
        reps = np.sort(first)
        assert len(reps) == size
        checks[max(inside)].append((size, [(p, C[p]['e'][reps]) for p in inside]))
    st['checks'] = sum(len(x) for x in checks)
    # the search itself: sdfs.exe (Rust); every leaf is re-checked exactly here
    path = os.path.join(S4.HERE, 'tmp', 'sdfs_%d.txt' % os.getpid())
    os.makedirs(os.path.dirname(path), exist_ok=True)
    left = max(1.0, deadline - time.time())
    with open(path, 'w') as f:
        f.write('%d %d %d %d %d' % (nV, k, 1 if first_only else 0, int(left), len(C)) + NL)
        for p, c in enumerate(C):
            f.write('%d %d' % (c['w'], len(contrib[p])) + NL)
            f.write(' '.join(map(str, contrib[p].ravel().tolist())) + NL)
            f.write(' '.join(map(str, c['e'].tolist())) + NL)
            f.write(str(len(subc[p])) + NL)
            for q, idx in subc[p]: f.write(str(q) + ' ' + ' '.join(map(str, np.asarray(idx).tolist())) + NL)
            f.write(str(len(checks[p])) + NL)
            for size, parts in checks[p]:
                f.write('%d %d' % (size, len(parts)) + NL)
                for q, idx in parts: f.write(str(q) + ' ' + ' '.join(map(str, np.asarray(idx).tolist())) + NL)
    res = subprocess.run([SDFS, path], capture_output=True, text=True).stdout.split(NL)
    try: os.remove(path)
    except OSError: pass
    if not res or not res[0].startswith('status'): raise Cut('sdfs failed')
    st['nodes'] = int(res[0].split()[3]); status = res[0].split()[1]
    out = []
    for line in res[1:]:
        if not line.startswith('sol'): continue
        ch = [int(x) for x in line.split()[1:]]
        tot = np.zeros(nV, dtype=np.int64)
        for q, c in enumerate(C): tot += contrib[q][ch[q]][c['e']]
        assert not (tot % nV).any()
        X = tot // nV
        assert np.abs(X).max() <= 1 and int(np.abs(X).sum()) == k
        assert S4.exact_ok(row, 1, X.reshape(nV, 1), n, row.lam), 'sdfs leaf is not an SDS'
        out.append(X)
    if status == 'cut' and not out: raise Cut('time')
    st['search'] = status
    return out
