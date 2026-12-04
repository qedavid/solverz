# Referee recomputation of Angle 2 (Z1-Z3) in exact integers.
# L(q, r): integer vectors A on Z_r, constant on the <q>-classes, sum q, all autocorrelations q^2*[g = 0] (checked in full).
# Join on U x Z_r: |U|*Y(u, j) = c + delta*A0(j) + eps*sum_{psi != 1} Re psi(u) A_psi(j), A_psi = A_psibar, c*r = |U|b + (eps-delta)q.
# Integrality checked level by level along a chain of subgroups of the dual (contractions to quotients of U).
import sys, itertools, math

def classes_ok(A, q, r):
    return all(A[(q * j) % r] == A[j] for j in range(r))

def Llist(q, r):
    # brute force over all integer vectors with square sum q^2 (r <= 11, q small): use class structure to enumerate
    reps = []; seen = set()
    for j in range(r):
        if j in seen: continue
        orb = set(); x = j
        while x not in orb: orb.add(x); x = x * q % r
        seen |= orb; reps.append(sorted(orb))
    out = []
    rng = range(-q, q + 1)
    for vals in itertools.product(rng, repeat=len(reps)):
        A = [0] * r
        for o, val in zip(reps, vals):
            for j in o: A[j] = val
        if sum(A) != q or sum(a * a for a in A) != q * q: continue
        if all(sum(A[j] * A[(j + g) % r] for j in range(r)) == 0 for g in range(1, r)): out.append(tuple(A))
    return out

def dual_chain(U):
    """characters of U (tuple of coefficients) in an order whose prefixes of size 2^i are subgroups; also the exponent table."""
    basis = []
    for i, o in enumerate(U):
        assert o in (2, 4)
        if o == 4:
            e = [0] * len(U); e[i] = 2; basis.append(tuple(e))
    for i, o in enumerate(U):
        if o == 2:
            e = [0] * len(U); e[i] = 1; basis.append(tuple(e))
    # order: all order-2 elements spanned first (the 2*gen of Z4 factors and the Z2 generators), then the Z4 generators
    gens4 = []
    for i, o in enumerate(U):
        if o == 4:
            e = [0] * len(U); e[i] = 1; gens4.append(tuple(e))
    basis = basis + gens4
    chars = [tuple(0 for _ in U)]
    for bvec in basis:
        new = [tuple((x + y) % o for x, y, o in zip(c, bvec, U)) for c in chars]
        assert not set(new) & set(chars)
        chars = chars + new
    return chars

def re_psi(c, u, U):
    k = sum(ci * ui * (4 // o) for ci, ui, o in zip(c, u, U)) % 4
    return (1, 0, -1, 0)[k]

def count(U, q, r, eps, delta, cap=10**9, want_example=False):
    uord = 1
    for o in U: uord *= o
    # c mod |U| from r*c = |U|*b + (eps - delta)*q; pick b = 0 (only c mod |U| matters)
    num = (eps - delta) * q
    c = (num * pow(r, -1, uord)) % uord  # c is congruent to this mod |U|
    L = Llist(q, r)
    if r == 3:
        L = sorted(set(L))  # for r = 3 the classes are trivial: L contains all shifts already
    chars = dual_chain(U)
    neg = lambda ch: tuple((-x) % o for x, o in zip(ch, U))
    els = list(itertools.product(*[range(o) for o in U]))
    # class representatives in chain order; level boundaries at 2^i
    rep_of = {}; order = []
    for ch in chars:
        cb = neg(ch)
        if cb in rep_of: rep_of[ch] = rep_of[cb]
        else: rep_of[ch] = ch; order.append(ch)
    # for each prefix size 2^i, the classes needed are those of chars[:2^i]; check after the last of them assigned
    levels = []
    i = 1
    while i <= len(chars):
        need = {rep_of[ch] for ch in chars[:i]}
        last = max(order.index(x) for x in need)
        levels.append((last, i, chars[:i]))
        i *= 2
    coef = {(ch, u): re_psi(ch, u, U) for ch in chars for u in els}
    assign = {}
    res = [0, None]
    def check(prefix, size):
        for u in els:
            for j in range(r):
                tot = 0
                for ch in prefix:
                    a = assign[rep_of[ch]]
                    if all(x == 0 for x in ch): tot += c + delta * a[j]
                    else: tot += eps * coef[(ch, u)] * a[j]
                if tot % size: return False
        return True
    def go(idx):
        if res[0] >= cap: return
        if idx == len(order):
            res[0] += 1
            if res[1] is None: res[1] = dict(assign)
            return
        ch = order[idx]
        for A in L:
            assign[ch] = A
            ok = all(check(pref, size) for last, size, pref in levels if last == idx)
            if ok: go(idx + 1)
        del assign[ch]
    go(0)
    return res[0], len(L), res[1]

if __name__ == "__main__":
    for q, r in ((7, 3), (13, 3), (19, 3), (31, 3), (37, 3), (43, 3), (11, 7), (3, 11), (5, 11)):
        print("L", q, r, len(Llist(q, r)), Llist(q, r)[:6], flush=True)

def subgroups(chars, U):
    add = lambda a, b: tuple((x + y) % o for x, y, o in zip(a, b, U))
    subs = set(); zero = tuple(0 for _ in U)
    frontier = [frozenset([zero])]
    subs.add(frozenset([zero]))
    while frontier:
        nxt = []
        for S in frontier:
            for g in chars:
                if g in S: continue
                T = set(S); changed = True
                while changed:
                    changed = False
                    for a in list(T):
                        for b in (g,) + tuple(T):
                            c = add(a, b)
                            if c not in T: T.add(c); changed = True
                T = frozenset(T)
                if T not in subs: subs.add(T); nxt.append(T)
        frontier = nxt
    return [S for S in subs if len(S) > 1]

def count2(U, q, r, eps, delta, cap=10**9):
    """as count, with an integrality check on every subgroup of the dual as soon as its classes are assigned"""
    uord = 1
    for o in U: uord *= o
    c = (((eps - delta) * q) * pow(r, -1, uord)) % uord
    L = sorted(set(Llist(q, r)))
    chars = dual_chain(U)
    neg = lambda ch: tuple((-x) % o for x, o in zip(ch, U))
    els = list(itertools.product(*[range(o) for o in U]))
    rep_of = {}; order = []
    for ch in chars:
        cb = neg(ch)
        if cb in rep_of: rep_of[ch] = rep_of[cb]
        else: rep_of[ch] = ch; order.append(ch)
    idx_of = {ch: order.index(rep_of[ch]) for ch in chars}
    trig = {}
    for S in subgroups(chars, U):
        last = max(idx_of[ch] for ch in S)
        # coefficient rows: for each u, list of (class index, multiplier) and the constant
        rows = []
        for u in els:
            cf = {}
            for ch in S:
                if all(x == 0 for x in ch): continue
                cf[idx_of[ch]] = cf.get(idx_of[ch], 0) + eps * re_psi(ch, u, U)
            rows.append(tuple(sorted(cf.items())))
        rows = sorted(set(rows))
        trig.setdefault(last, []).append((len(S), rows))
    assign = [None] * len(order)
    res = [0]
    zero_idx = 0
    assert all(x == 0 for x in order[0])
    def ok(idx):
        for size, rows in trig.get(idx, []):
            for row in rows:
                for j in range(r):
                    tot = c + delta * assign[0][j] + sum(m * assign[i][j] for i, m in row)
                    if tot % size: return False
        return True
    def go(idx):
        if res[0] >= cap: return
        if idx == len(order): res[0] += 1; return
        for A in L:
            assign[idx] = A
            if ok(idx): go(idx + 1)
        assign[idx] = None
    go(0)
    return res[0], len(L)
