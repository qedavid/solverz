"""Controls on every stored object (objects/O*.txt) on U x V, |U| >= 2 a 2-group, |V| = w odd > 1, n even square,
gcd(n, w) = 1, any lambda. Checks S1 (rigid spike on every Sylow part P where all primes of n are sc), the
centroid identities h = (c_X)_P, g = (c_W)_P when a multiplier t != 1 mod p exists, S2 (h = g if S != 0, L cap P = 0),
the S5 predicate (fires => S = 0) and K3 (hypotheses and S != 0 => s = +-2^e mod 2w)."""
import glob, re, sys, itertools, math
from math import gcd
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import factor, sc, powers, analyse, lcm

def load(path):
    L = open(path).read().split('\n')
    m = re.match(r'(\S+) \((-?\d+),(-?\d+),(-?\d+)\)', L[0])
    fac = [int(x[1:]) for x in m[1].split('x')]
    v, k, lam = int(m[2]), int(m[3]), int(m[4])
    D = {}
    for ln in L[1:]:
        t = ln.split()
        if not t: continue
        D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == '+' else -1
    return fac, v, k, lam, D

def run(path, verbose=False):
    fac, v, k, lam, D = load(path)
    n = k - lam
    a2 = []; odd = []
    for c in fac:
        t = 1
        while c % 2 == 0: c //= 2; t *= 2
        a2.append(t); odd.append(c)
    U = math.prod(a2); w = math.prod(odd)
    if U < 2 or w < 2 or n <= 0 or n % 2 or gcd(n, w) != 1: return None
    R = math.isqrt(n)
    if R * R != n: return None
    vidx = [i for i in range(len(fac)) if odd[i] > 1]
    uidx = [i for i in range(len(fac)) if a2[i] > 1]
    Velems = list(itertools.product(*[range(odd[i]) for i in vidx]))
    X0 = {x: 0 for x in Velems}
    taus = [b for b in itertools.product((0, 1), repeat=len(uidx)) if any(b)]
    Xt = {b: {x: 0 for x in Velems} for b in taus}
    for g, val in D.items():
        x = tuple(g[i] % odd[i] for i in vidx)
        u = [g[i] % a2[i] for i in uidx]
        X0[x] += val
        for b in taus:
            Xt[b][x] += val * (-1) ** sum(bi * ui for bi, ui in zip(b, u))
    s = sum(X0.values())
    add = lambda x, y: tuple((x[j] + y[j]) % odd[vidx[j]] for j in range(len(vidx)))
    # sanity autocorrelations
    for y in Velems:
        a0 = sum(X0[x] * X0[add(x, y)] for x in Velems)
        exp0 = (n if not any(y) else 0) + lam * U
        assert a0 == exp0, (path, 'X0', y, a0, exp0)
        for b in taus:
            at = sum(Xt[b][x] * Xt[b][add(x, y)] for x in Velems)
            assert at == (n if not any(y) else 0), (path, 'Xt', b, y, at)
    S = frozenset(x for x in Velems if X0[x] % 2)
    for b in taus: assert S == frozenset(x for x in Velems if Xt[b][x] % 2)
    Lst = [z for z in Velems if all(add(x, z) in S for x in S)] if S else Velems
    expV = 1
    for i in vidx: expV = lcm(expV, odd[i])
    M = None
    for q in factor(n):
        M = powers(q, expV) if M is None else M & powers(q, expV)
    msgs = []; bad = []
    for p in factor(w):
        pe = [p ** factor(odd[i]).get(p, 0) for i in vidx]
        sizeP = math.prod(pe); expP = max(pe)
        if not all(sc(q, expP) for q in factor(n)): continue
        proj = lambda x: tuple(x[j] % pe[j] for j in range(len(vidx)))
        def contract(F):
            C = {}
            for x, val in F.items(): C[proj(x)] = C.get(proj(x), 0) + val
            return C
        def spike(C):
            vals = sorted(set(C.values()))
            if len(C) < sizeP: vals = sorted(set(list(C.values()) + [0]))
            for e in (1, -1):
                for h in C:
                    base = C[h] - e * R
                    if all(C.get(y, 0) == base + (e * R if y == h else 0) for y in set(C) | {h}) and len(C) == sizeP:
                        return e, h, base
            return None
        cX = contract(X0); sp = spike(cX)
        if sp is None: bad.append(f'S1 fails X0 on P={p}'); continue
        eps, h, base = sp
        assert (s - eps * R) % sizeP == 0 and base * sizeP + eps * R == s
        tm = [t for t in M if t % p != 1]
        # centroid c = s^{-1} sum X(x) x in V
        def centroid(F, tot):
            inv = pow(tot, -1, expV)
            return tuple((inv * sum(val * x[j] for x, val in F.items())) % odd[vidx[j]] for j in range(len(vidx)))
        LP0 = all(not any(proj(z)) or False for z in Lst if any(proj(z))) and not any(any(proj(z)) for z in Lst)
        for b in taus:
            cW = contract(Xt[b]); spw = spike(cW)
            r = sum(Xt[b].values())
            if spw is None or spw[2] != 0 or spw[0] * R != r: bad.append(f'S1 fails W{b} on P={p}'); continue
            g = spw[1]
            if tm:
                if proj(centroid(X0, s)) != h: bad.append(f'centroid X0 P={p}')
                if proj(centroid(Xt[b], r)) != g: bad.append(f'centroid W{b} P={p}')
            if S and LP0 and tm and h != g: bad.append(f'S2 FAILS P={p} tau={b}')
            msgs.append(f'P={p}^{round(math.log(sizeP, p))} eps={eps} c={base} h={h} g={g} {"h=g" if h == g else "h!=g"} t={len(tm)>0} LP0={LP0}')
    a = analyse(v, k, lam, fac)
    if a and a['S5'] and S: bad.append('S5 fires but S nonempty')
    if a and a['K3'] and S:
        e2 = round(math.log(n, 4))
        if not ((s - 2 ** e2) % (2 * w) == 0 or (s + 2 ** e2) % (2 * w) == 0): bad.append('K3 congruence fails')
        if U == 2 and lam != 0: bad.append('K3 says S empty for U=Z2')
    return dict(path=path, key=f'{fac} ({v},{k},{lam})', n=n, U=U, w=w, s=s, S=len(S), L=len(Lst),
                S5=a['S5'] if a else None, K3=a['K3'] if a else None, msgs=msgs, bad=bad)

if __name__ == '__main__':
    files = sorted(glob.glob(sys.argv[1] + '/O*.txt'), key=lambda f: int(re.findall(r'O(\d+)', f)[0]))
    nobj = 0
    for f in files:
        try:
            res = run(f)
        except AssertionError as e:
            print('ASSERT', f, e); continue
        if res is None: continue
        nobj += 1
        print(os.path.basename(res['path']), res['key'], f"n={res['n']} |U|={res['U']} s={res['s']} |S|={res['S']} |L|={res['L']}",
              f"S5={res['S5']} K3={res['K3']}", '|', ' ; '.join(res['msgs']), '| BAD:' + ','.join(res['bad']) if res['bad'] else '')
    print('objects checked:', nobj)
