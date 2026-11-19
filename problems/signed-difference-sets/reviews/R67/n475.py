"""H96: independent exact orbit search for SDS on Z_475 with n = 121 under the C9 group <11> (63 orbits). Shares no
code with F4/F2. D is fixed by 11 (Lean IsSDS.exists_translate_fixed') and has one minus sign, moved to 0 (a point
fixed by 11). Character values in GF(p), p = 1 mod 475 (a homomorphic image: a true solution passes every mod-p
test). Exact supports of character classes on orbits by integer reduction mod cyclotomic polynomials. Search: the
orbits inside 5Z_475 first, testing every class whose exact support lies there; survivors checked exactly in Z.
Usage: n475.py [target n] [plant=seed]"""
import sys, math, itertools, random
import numpy as np
V = 475; T = 11

def isprime(m):
    if m < 2: return False
    for d in range(2, math.isqrt(m) + 1):
        if m % d == 0: return False
    return True

import functools
@functools.lru_cache(None)
def cyclo(d):
    num = [-1] + [0] * (d - 1) + [1]
    for k in range(1, d):
        if d % k == 0:
            den = list(cyclo(k)); q = [0] * (len(num) - len(den) + 1); r = num[:]
            for i in range(len(q) - 1, -1, -1):
                c = r[i + len(den) - 1] // den[-1]; q[i] = c
                for j, b in enumerate(den): r[i + j] -= c * b
            assert not any(r[:len(den) - 1]); num = q
    return tuple(num)

def is_zero_root_sum(exps, d):
    f = [0] * d
    for x in exps: f[x % d] += 1
    ph = cyclo(d); r = f[:]
    for i in range(len(r) - 1, len(ph) - 2, -1):
        c = r[i]
        if c:
            for j, b in enumerate(ph): r[i - len(ph) + 1 + j] -= c * b
    return not any(r[:len(ph) - 1])

def main(ntarget=121, plant=None):
    orbits = []; seen = set()
    for x in range(V):
        if x in seen: continue
        o = sorted({x * pow(T, f, V) % V for f in range(15)}); orbits.append(o); seen.update(o)
    assert len(orbits) == 63 and orbits[0] == [0]
    classes = orbits
    sup = []
    for c in classes:
        j = c[0]; g = math.gcd(j, V); d = V // g
        sup.append([oi for oi, O in enumerate(orbits) if d == 1 or not is_zero_root_sum([(j * x % V) // g for x in O], d)])
    p = next(m for m in range(475 * 2000000 + 1, 2 ** 31, 475) if isprime(m))
    fac = [q for q in range(2, 50000) if isprime(q) and (p - 1) % q == 0]
    rest = p - 1
    for q in fac:
        while rest % q == 0: rest //= q
    assert rest == 1 or isprime(rest)
    if rest > 1: fac.append(rest)
    gen = next(a for a in range(2, p) if all(pow(a, (p - 1) // r, p) != 1 for r in fac))
    z = pow(gen, (p - 1) // V, p)
    assert pow(z, V, p) == 1 and pow(z, V // 5, p) != 1 and pow(z, V // 19, p) != 1
    val = {}
    for j in range(V):
        for oi, O in enumerate(orbits): val[(j, oi)] = sum(pow(z, j * x % V, p) for x in O) % p
    for ci, c in enumerate(classes):
        assert all((val[(c[0], oi)] != 0) == (oi in sup[ci]) for oi in range(63)), ci
    inK = [oi for oi, O in enumerate(orbits) if all(x % 5 == 0 for x in O)]
    clsA = [ci for ci in range(63) if set(sup[ci]) <= set(inK) and ci != 0]
    print('orbits', len(orbits), 'orbits in 5Z_475', len(inK), 'classes supported there', len(clsA), 'p', p)
    tgt = {ci: ntarget % p for ci in clsA}
    planted = None
    if plant is not None:
        rnd = random.Random(plant); planted = sorted(oi for oi in inK if oi != 0 and rnd.random() < 0.5)
        for ci in clsA:
            j = classes[ci][0]; jn = (-j) % V
            a = (-val[(j, 0)] + sum(val[(j, oi)] for oi in planted)) % p
            b = (-val[(jn, 0)] + sum(val[(jn, oi)] for oi in planted)) % p
            tgt[ci] = a * b % p
    blocks = {}
    for oi in inK:
        if oi == 0: continue
        blocks.setdefault(orbits[oi][0] % 25, []).append(oi)
    bl = [blocks[b] for b in sorted(blocks)]
    print('blocks', [len(b) for b in bl], 'free orbits', sum(len(b) for b in bl))
    def block_table(B):
        subs = list(itertools.product((0, 1), repeat=len(B)))
        tab = {}
        for ci in clsA:
            j = classes[ci][0]; jn = (-j) % V
            tab[(ci, 0)] = np.array([sum(val[(j, o)] for o, s in zip(B, u) if s) % p for u in subs], dtype=np.int64)
            tab[(ci, 1)] = np.array([sum(val[(jn, o)] for o, s in zip(B, u) if s) % p for u in subs], dtype=np.int64)
        return subs, tab
    BT = [block_table(B) for B in bl]
    m0 = {ci: (-val[(classes[ci][0], 0)]) % p for ci in clsA}
    m0n = {ci: (-val[((-classes[ci][0]) % V, 0)]) % p for ci in clsA}
    def ndist(ci): return max(len(set(zip(t[1][(ci, 0)].tolist(), t[1][(ci, 1)].tolist()))) for t in BT)
    cheap = [ci for ci in clsA if ndist(ci) <= 16]; rest = [ci for ci in clsA if ci not in cheap]
    groups = []
    for t in BT:
        g = {}
        for u in range(len(t[0])):
            g.setdefault(tuple((int(t[1][(ci, 0)][u]), int(t[1][(ci, 1)][u])) for ci in cheap), []).append(u)
        groups.append(g)
    keyl = [list(g) for g in groups]
    print('cheap classes', len(cheap), 'keys per block', [len(k) for k in keyl])
    good = []
    for combo in itertools.product(*keyl):
        if all((m0[ci] + sum(k[c][0] for k in combo)) % p * ((m0n[ci] + sum(k[c][1] for k in combo)) % p) % p == tgt[ci]
               for c, ci in enumerate(cheap)):
            good.append(combo)
    print('key tuples passing the cheap classes', len(good))
    survivors = []; grid = 0
    def sums(blks, cand, ci, sd):
        mg = np.meshgrid(*[np.array(c) for c in cand], indexing='ij')
        s = np.zeros(mg[0].size, dtype=np.int64)
        for b, m in zip(blks, mg): s = (s + BT[b][1][(ci, sd)][m.ravel()]) % p
        return s, [m.ravel() for m in mg]
    for combo in good:
        cand = [groups[b][combo[b]] for b in range(5)]
        LV = {}; RVv = {}
        for ci in rest:
            for sd in (0, 1):
                LV[(ci, sd)], Lix = sums((0, 1, 2), cand[:3], ci, sd)
                RVv[(ci, sd)], Rix = sums((3, 4), cand[3:], ci, sd)
        if not rest:
            Lix = [m.ravel() for m in np.meshgrid(*[np.array(c) for c in cand[:3]], indexing='ij')]
            Rix = [m.ravel() for m in np.meshgrid(*[np.array(c) for c in cand[3:]], indexing='ij')]
        nl = len(Lix[0]); nr = len(Rix[0]); grid += nl * nr
        step = max(1, 4000000 // max(nr, 1))
        for l0 in range(0, nl, step):
            li = np.repeat(np.arange(l0, min(nl, l0 + step)), nr); ri = np.tile(np.arange(nr), min(nl, l0 + step) - l0)
            for ci in rest:
                a = (LV[(ci, 0)][li] + RVv[(ci, 0)][ri] + m0[ci]) % p
                b = (LV[(ci, 1)][li] + RVv[(ci, 1)][ri] + m0n[ci]) % p
                ok = (a * b) % p == tgt[ci]; li = li[ok]; ri = ri[ok]
                if not len(li): break
            for x, y in zip(li, ri):
                survivors.append((int(Lix[0][x]), int(Lix[1][x]), int(Lix[2][x]), int(Rix[0][y]), int(Rix[1][y])))
    print('grid pairs tested', grid)
    print('mod-p survivors', len(survivors))
    sols = []
    def setof(sv):
        S = []
        for b, (subs, _), u in zip(bl, BT, sv): S += [o for o, s in zip(b, subs[u]) if s]
        return sorted(S)
    def autoc(S):
        D = np.zeros(V, dtype=np.int64); D[0] = -1
        for oi in S: D[orbits[oi]] = 1
        idx = np.arange(V); return np.array([int((D[(idx + g) % V] * D).sum()) for g in range(0, V, 5)])
    if planted is not None: Tpl = autoc(planted)
    for sv in survivors:
        S = setof(sv); f = autoc(S)
        if planted is not None: good = np.array_equal(f, Tpl)
        else:
            f[0] -= ntarget
            good = all(f[i] == f[(i + 19) % 95] for i in range(95))
        if good: sols.append(S)
    print('exact solutions on 5Z_475', len(sols))
    if planted is not None: print('planted', planted, 'recovered', planted in sols)
    for s in sols[:10]: print('  sol', s)
    return sols, orbits, sup, clsA

if __name__ == '__main__':
    nt = int(sys.argv[1]) if len(sys.argv) > 1 else 121
    pl = int(sys.argv[2][6:]) if len(sys.argv) > 2 and sys.argv[2].startswith('plant=') else None
    main(nt, pl)
