# A3 for any abelian group ("spectral tomography"): D is fixed by its character values; each value comes from the
# complete list of alpha in Z[zeta_w] with alpha conj(alpha) = n (spec4.full_solutions, no multiplier theorem).
# Depth-first search over the classes of characters, ordered so that small subgroups H of the dual complete early;
# when H completes, sum over H of psi(D) conj(psi)(h) = |H| * (sum of D over the coset h + H^perp): divisible by |H|,
# at most |G|/|H| in modulus, total support k with the right parity. Cyclic H by a hash join, the others by a test.
# Translation is fixed at the dual basis characters; the sign by s >= 0.
import sys, os, math, time, itertools
import numpy as np
import join as J
import spec4 as S4
from join import Cut

class Found(Exception): pass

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
    out, chosen, nodes = [], [0] * len(C), [0]
    def ok_sums(tot, size):
        """tot = size * (coset sums of D over a subgroup of index `size`)."""
        if (tot % size).any(): return False
        q = np.abs(tot // size)
        f = nV // size
        if (q > f).any(): return False
        sa = int(q.sum())
        if sa > k or (k - sa) % 2: return False
        return int((2 * ((f - q) // 2)).sum()) >= k - sa
    def rec(p):
        if p == len(C):
            tot = np.zeros(nV, dtype=np.int64)
            for q, c in enumerate(C): tot += contrib[q][chosen[q]][c['e']]
            if (tot % nV).any(): return
            X = tot // nV
            if np.abs(X).max() > 1 or int(np.abs(X).sum()) != k: return
            if S4.exact_ok(row, 1, X.reshape(nV, 1), n, row.lam):
                out.append(X.copy())
                if first_only: raise Found()
            return
        c = C[p]; w = c['w']
        base = np.zeros(w, dtype=np.int64)
        for q, idx in subc[p]: base += contrib[q][chosen[q]][idx]
        for j in sig[p].get(((-base) % w).tobytes(), ()):
            nodes[0] += 1
            if nodes[0] & 0xfff == 0 and (time.time() > deadline or nodes[0] > node_cap): raise Cut('time')
            chosen[p] = j
            if not ok_sums(base + contrib[p][j], w): continue
            good = True
            for size, parts in checks[p]:
                tot = np.zeros(size, dtype=np.int64)
                for q, idx in parts: tot += contrib[q][chosen[q]][idx]
                if not ok_sums(tot, size): good = False; break
            if good: rec(p + 1)
    try: rec(0)
    except Found: pass
    st['nodes'] = nodes[0]
    return out
