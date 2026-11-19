"""Independent q = 2 stage-1 check (H96 refuter; shares no code with F4).
For G = prod Z_m (inv), n = k - lam with gcd(v, n) = 1: M = {t mod e : t = p^f mod e for every prime p | n}.
G' = ker(e/2), p0 = (e/2)G generator. For an SDS D fixed by M (Lean IsSDS.exists_translate_fixed'), the odd part
w(y) = D(y) - D(y + p0) on G' is M-invariant, odd under +p0, entries in {-2..2}, and w w* = 2n (d_0 - d_p0) in Z[G'].
Variables: M-orbits O on G' with O != O + p0 (value a on O, -a on O + p0); orbits with O = O + p0 are forced 0.
Enumerates every solution by meet in the middle on the weight sum_O |O| a^2 = n (plus, if an order-2 character odd
on P exists, its value +-2 sqrt(n), both signs), then checks w w* exactly in integers.
Usage: q2check.py v1,v2,... n   [plant=seed]"""
import sys, math, itertools, random
from collections import defaultdict
import numpy as np

def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def mgroup(e, n):
    M = None
    for p in primes(n):
        S = {pow(p, f, e) for f in range(e)}
        M = S if M is None else (M & S)
    return sorted(M)

def setup(inv, n):
    e = math.lcm(*inv); h = e // 2
    assert e % 4 == 0
    els = list(itertools.product(*[range(m) for m in inv]))
    Gp = [x for x in els if all((h * a) % m == 0 for a, m in zip(x, inv))]
    imgs = {tuple((h * a) % m for a, m in zip(x, inv)) for x in els}
    assert len(imgs) == 2, 'P must have order 2'
    p0 = [x for x in imgs if any(x)][0]
    idx = {x: i for i, x in enumerate(Gp)}
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, inv))
    M = mgroup(e, n)
    seen = {}; pairs = []; forced = 0
    for x in Gp:
        if x in seen: continue
        O = {tuple((t * a) % m for a, m in zip(x, inv)) for t in M}
        Op = {add(y, p0) for y in O}
        for y in O | Op: seen[y] = 1
        if O == Op: forced += len(O); continue
        assert not (O & Op)
        pairs.append((sorted(idx[y] for y in O), sorted(idx[y] for y in Op)))
    # order-2 characters of G' odd on p0: chi(y) = (-1)^{<c, y>} restricted; build all characters of G' of order <= 2
    # as functions on G' and keep those with chi(p0) = -1 (search over c in prod Z_m, chi_c(y) = exp(2 pi i sum c_j y_j / m_j)).
    odd2 = None
    for c in els:
        vals = []
        ok = True
        for y in Gp:
            num = sum(cj * yj * (e // m) for cj, yj, m in zip(c, y, inv)) % e
            if num == 0: vals.append(1)
            elif 2 * num == e: vals.append(-1)
            else: ok = False; break
        if ok and vals[idx[p0]] == -1: odd2 = vals; break
    return dict(e=e, M=M, Gp=Gp, idx=idx, p0=p0, pairs=pairs, forced=forced, odd2=odd2, add=add)

def autoc(S, w):
    """w: array over G' (len N); returns array c[g] = sum_y w[y+g] w[y]."""
    Gp, idx, add = S['Gp'], S['idx'], S['add']
    N = len(Gp)
    if 'shift' not in S:
        S['shift'] = np.array([[idx[add(y, g)] for y in Gp] for g in Gp])
    return (w[..., S['shift']] * w[..., None, :]).sum(-1)

def wvec(S, assign):
    w = np.zeros(len(S['Gp']), dtype=np.int64)
    for (O, Op), a in zip(S['pairs'], assign):
        w[O] = a; w[Op] = -a
    return w

def solve(inv, n, target=None):
    S = setup(inv, n); pr = S['pairs']; r = len(pr)
    N = len(S['Gp']); i0 = S['idx'][tuple(0 for _ in inv)]; ip = S['idx'][S['p0']]
    if target is None:
        target = np.zeros(N, dtype=np.int64); target[i0] = 2 * n; target[ip] = -2 * n
    nn = int(target[i0]) // 2
    sz = [len(O) for O, _ in pr]
    info = dict(M=len(S['M']), Gp=N, pairs=r, forced=S['forced'], maxweight=4 * sum(sz), odd2=S['odd2'] is not None)
    if 4 * sum(sz) < nn: return info, []
    o2 = S['odd2']
    lin = [sum(o2[j] for j in O) - sum(o2[j] for j in Op) if o2 else 0 for O, Op in pr]
    root = math.isqrt(int(target @ np.array(o2))) if o2 else None   # chi(w w*) = chi(w)^2 for real chi
    if o2 and root * root != int(target @ np.array(o2)): info['nonsquare'] = True; return info, []
    order = sorted(range(r), key=lambda j: -sz[j])
    L, R = order[::2], order[1::2]
    def half(ix):
        tab = defaultdict(list)
        for vals in itertools.product((-2, -1, 0, 1, 2), repeat=len(ix)):
            wt = sum(sz[j] * a * a for j, a in zip(ix, vals))
            if wt > nn: continue
            ln = sum(lin[j] * a for j, a in zip(ix, vals))
            tab[(wt, ln)].append(vals)
        return tab
    TL, TR = half(L), half(R)
    cands = 0; sols = []
    for (wt, ln), lv in TL.items():
        needs = [(nn - wt, sg * root - ln) for sg in ((1, -1) if root else (0,))] if o2 else [(nn - wt, 0)]
        for key in set(needs):
            rv = TR.get(key)
            if not rv: continue
            for a in lv:
              for c0 in range(0, len(rv), 2000):
                batch = []
                for b in rv[c0:c0 + 2000]:
                    full = [0] * r
                    for j, x in zip(L, a): full[j] = x
                    for j, x in zip(R, b): full[j] = x
                    batch.append(full)
                cands += len(batch)
                W = np.stack([wvec(S, f) for f in batch])
                C = autoc(S, W)
                good = np.all(C == target[None, :], axis=1)
                for f, g in zip(batch, good):
                    if g: sols.append(f)
    info['candidates'] = cands
    return info, sols

if __name__ == '__main__':
    inv = tuple(int(x) for x in sys.argv[1].split(',')); n = int(sys.argv[2])
    if len(sys.argv) > 3 and sys.argv[3].startswith('plant='):
        S = setup(inv, n); rnd = random.Random(int(sys.argv[3][6:]))
        a0 = [rnd.choice((2, -2, 1, -1, 0, 0)) for _ in S['pairs']]
        w0 = wvec(S, a0); T = autoc(S, w0[None, :])[0]
        info, sols = solve(inv, n, target=T)
        print(inv, 'plant', sys.argv[3], info, 'solutions', len(sols), 'recovered', a0 in sols or [-x for x in a0] in sols)
    else:
        info, sols = solve(inv, n)
        print(inv, n, info, 'solutions', len(sols))
