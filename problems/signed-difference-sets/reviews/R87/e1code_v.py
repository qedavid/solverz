"""E1 with V: on G = (cyclic factors), the F2 space of f mod 2 with every character value in 2Z[zeta_o]
(reduction mod Phi_o over F2), and whether every such f has even sums on the fibres of G -> Z2 x Z2 x V
(parities of coordinates ci, cj; V = the odd parts of all coordinates)."""
import itertools, math, sys
def polymod2(a, m):  # a, m as int bitmasks (bit i = x^i), F2
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a
def polymul2(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def cyclo_int(o):  # integer cyclotomic polynomial coefficients
    from functools import reduce
    # x^o - 1 = prod_{d | o} Phi_d
    P = {}
    for d in range(1, o + 1):
        if o % d: continue
        num = [0] * (d + 1); num[0] = -1; num[d] = 1
        for e in range(1, d):
            if d % e == 0:
                # divide num by P[e]
                q = [0] * (len(num) - len(P[e]) + 1); r = num[:]
                for i in range(len(r) - 1, len(P[e]) - 2, -1):
                    c = r[i] // P[e][-1]; q[i - len(P[e]) + 1] = c
                    for j, pc in enumerate(P[e]): r[i - len(P[e]) + 1 + j] -= c * pc
                num = q
        P[d] = num
    return P[o]
def phi2(o):
    c = cyclo_int(o); return sum(1 << i for i, x in enumerate(c) if x % 2)
def check(mods, ci, cj):
    els = list(itertools.product(*[range(m) for m in mods])); n = len(els)
    rows = []
    for chi in itertools.product(*[range(m) for m in mods]):
        E = 1
        for m in mods: E = math.lcm(E, m)
        coef = [c * (E // m) % E for c, m in zip(chi, mods)]
        g0 = E
        for x in coef: g0 = math.gcd(g0, x)
        o = E // g0
        P = phi2(o) if o > 1 else 0b10  # x - 1 -> F2: x + 1 ; trivial char: value = sum, use modulus x+1 (x=1)
        if o == 1: P = 0b11
        d = P.bit_length() - 1
        funcs = [0] * d
        for i, g in enumerate(els):
            t = (sum(a * u for a, u in zip(coef, g)) % E) // g0 if o > 1 else 0
            r = polymod2(1 << t, P)
            b = 0
            while r:
                if r & 1: funcs[b] ^= 1 << i
                r >>= 1; b += 1
        rows.extend(funcs)
    piv = {}
    for r in rows:
        for b in reversed(range(n)):
            if not (r >> b) & 1: continue
            if b in piv: r ^= piv[b]
            else: piv[b] = r; break
    keys = sorted(piv)
    for b in keys:
        for b2 in keys:
            if b2 != b and (piv[b2] >> b) & 1: piv[b2] ^= piv[b]
    free = [b for b in range(n) if b not in piv]
    basis = []
    for fb in free:
        vec = 1 << fb
        for b, r in piv.items():
            if (r >> fb) & 1: vec |= 1 << b
        basis.append(vec)
    two = [m & -m for m in mods]; odd = [m // t for m, t in zip(mods, two)]
    masks = {}
    for i, g in enumerate(els):
        key = (g[ci] % 2, g[cj] % 2) + tuple(x % o for x, o in zip(g, odd))
        masks[key] = masks.get(key, 0) | (1 << i)
    bad = sum(1 for vec in basis if any((vec & mk).bit_count() % 2 for mk in masks.values()))
    return len(basis), bad
for mods, ci, cj in [((4, 24), 0, 1), ((4, 40), 0, 1), ((12, 24), 0, 1), ((8, 24), 0, 1), ((4, 8, 3), 0, 1),
                     ((2, 40), 0, 1), ((4, 20), 0, 1), ((2, 24), 0, 1)]:
    print(mods, check(list(mods), ci, cj), flush=True)
