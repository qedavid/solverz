"""Cross-constant subgroups N of order 8 (index 32, not scanned by scratch/transfer/scan2.py) for the SDS on Z2^8.
Walsh criterion: with s(a) = W(a)/sqrt(n) (all |W| = sqrt n off 0), D is cross-constant over N iff s is affine on every
coset of U = N^perp other than U; cross-constant and flat iff also s is affine on U minus 0 (one sign times a character).
Validated: the same test at dim U = 4,3 (|N| = 16, 32) must reproduce scan2's hit counts."""
import os, sys, itertools, csv, re, collections
def load(p):
    f = open(p); h = f.readline().split(); ms = [int(t[1:]) for t in h[0].split('x')]; vkl = tuple(map(int, h[1].strip('()').split(',')))
    D = {}
    for line in f:
        t = line.split()
        if t: D[int(''.join(t[:-1]), 2)] = 1 if t[-1] == '+' else -1
    return ms, vkl, D
pc = [bin(i).count('1') & 1 for i in range(256)]
def rref_spaces(n, d):
    for piv in itertools.combinations(range(n), d):
        free = [[c for c in range(n) if c > p and c not in piv] for p in piv]
        for bits in itertools.product(*[itertools.product((0, 1), repeat=len(f)) for f in free]):
            rows = []
            for p, f, b in zip(piv, free, bits):
                r = 1 << p
                for c, x in zip(f, b):
                    if x: r |= 1 << c
                rows.append(r)
            yield rows
def span(rows):
    S = [0]
    for r in rows: S = S + [x ^ r for x in S]
    return S
def affine_on(s, a, basis, Uel, skip0=False):
    base = s[a] if not skip0 else None
    if skip0:  # on U minus 0: s(u) = eps * (-1)^{t.u}; fit eps,t from basis and the sum of the first two
        b = basis
        if len(b) < 2: return True
        e1, e2 = s[b[0]], s[b[1]]
        eps = s[b[0] ^ b[1]] * e1 * e2
        chi = [s[x] * eps for x in b]
        for idx, u in enumerate(Uel[1:], 1):
            v = eps
            for j, x in enumerate(b):
                if idx >> j & 1: v *= chi[j]
            if s[u] != v: return False
        return True
    f = [s[a ^ x] * base for x in basis]
    for idx, u in enumerate(Uel):
        v = base
        for j in range(len(basis)):
            if idx >> j & 1: v *= f[j]
        if s[a ^ u] != v: return False
    return True
out = {}
for name in sys.argv[2:]:
    ms, (v, k, lam), D = load(os.path.join('objects', name + '.txt'))
    assert ms == [2] * 8
    W = [sum(c * (1 - 2 * pc[a & x]) for x, c in D.items()) for a in range(256)]
    r = int(round((k - lam) ** 0.5)); assert all(abs(w) == r for w in W[1:]), name
    s = [w // r for w in W]
    dimU = int(sys.argv[1]); cc = fl = 0
    for basis in rref_spaces(8, dimU):
        Uel = span(basis); U = set(Uel); reps = []; seen = set()
        for a in range(256):
            if a not in seen:
                reps.append(a); seen |= {a ^ u for u in Uel}
        if all(affine_on(s, a, basis, Uel) for a in reps if a not in U):
            cc += 1
            if affine_on(s, 0, basis, Uel, skip0=True): fl += 1
    out[name] = (cc, fl); print(name, (v, k, lam), '|N| =', 2 ** (8 - dimU), 'cross-constant', cc, 'flat', fl, flush=True)
