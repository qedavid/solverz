"""Independent check of Rule E's E1: the F2 space C of f : U -> Z (mod 2) with every character value in 2Z[zeta]
(including the trivial character); does every f in C have even sums over the fibres of U -> Z2 x Z2 (through a
chosen pair of coordinates)? Characters reduced mod 2 in F2[x]/(x^(2^(e-1)) + 1)."""
import itertools, sys

def code_basis(mods, use_trivial=True, only_orders=None):
    els = list(itertools.product(*[range(m) for m in mods]))
    idx = {g: i for i, g in enumerate(els)}
    E = max(mods)
    rows = []
    for chi in itertools.product(*[range(m) for m in mods]):
        E = 1
        for m in mods: E = E * m // __import__('math').gcd(E, m)
        coef = [c * (E // m) % E for c, m in zip(chi, mods)]
        g0 = E
        for x in coef: g0 = __import__('math').gcd(g0, x)
        o = E // g0  # order of chi
        if o == 1 and not use_trivial: continue
        if only_orders and o not in only_orders: continue
        half = max(o // 2, 1)
        func = [0] * half
        for g in els:
            t = (sum(a * u for a, u in zip(coef, g)) % E) // g0 if o > 1 else 0
            if o > 1: t = t % half  # x^half = -1 = 1 mod 2
            func[t] ^= 1 << idx[g]
        rows.extend(func)
    # kernel of the linear map f -> (row . f) over F2: solve via elimination
    n = len(els)
    piv = {}
    for r in rows:
        for b in reversed(range(n)):
            if not (r >> b) & 1: continue
            if b in piv: r ^= piv[b]
            else:
                piv[b] = r; break
    # reduced echelon -> kernel basis
    # build full reduction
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
    return els, basis

def check(mods, ci, cj):
    els, basis = code_basis(mods)
    bad = 0
    for vec in basis:
        sums = {}
        for i, g in enumerate(els):
            if (vec >> i) & 1:
                key = (g[ci] % 2, g[cj] % 2)
                sums[key] = sums.get(key, 0) ^ 1
        if any(sums.values()): bad += 1
    return len(basis), bad

if __name__ == '__main__':
    shapes = [((4, 8), 0, 1), ((8, 8), 0, 1), ((4, 16), 0, 1), ((8, 16), 0, 1), ((4, 32), 0, 1), ((2, 4, 8), 1, 2),
              ((4, 4, 8), 1, 2), ((4, 4), 0, 1), ((2, 8), 0, 1), ((2, 16), 0, 1), ((2, 32), 0, 1), ((2, 2, 8), 1, 2),
              ((2, 4, 4), 1, 2), ((2, 2, 4), 1, 2)]
    for mods, ci, cj in shapes:
        dim, bad = check(mods, ci, cj)
        print(mods, 'pair', (mods[ci], mods[cj]), 'dim C =', dim, 'basis vectors with an odd fibre sum:', bad, flush=True)
