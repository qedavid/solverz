"""H94 set-level controls: on every known set (worktree objects/) of a row under hypothesis H, check exactly-enough
(float FFT, tolerance 1e-6, values are algebraic integers of size <= 500) the block structure, rule B congruence on
every subgroup B of order p^(a+1) of the dual of U_p, the M1 premise (mass-m fibres are cosets, mu >= m) and the Z2
types (exact, mod 2 via levels). Then a broken input: one entry changed must fail."""
import glob, re, itertools, math, collections, sys, cmath
import numpy as np
import core

OBJ = core.WT + '/objects'

def load(path):
    L = open(path, encoding='utf-8').read().split('\n')
    mt = re.match(r'\s*((?:C\d+x?)+)\s*\((-?\d+),\s*(-?\d+),\s*(-?\d+)\)', L[0])
    if not mt: return None
    fac = [int(x) for x in re.findall(r'C(\d+)', mt[1])]
    v, k, lam = int(mt[2]), int(mt[3]), int(mt[4])
    D = np.zeros(fac, dtype=np.int64)
    for l in L[1:]:
        a = l.split()
        if not a: continue
        D[tuple(int(x) for x in a[:-1])] = 1 if a[-1] == '+' else -1
    return fac, v, k, lam, D

def is_sds(D, k, lam):
    if int(np.abs(D).sum()) != k: return False
    for g in itertools.product(*[range(q) for q in D.shape]):
        c = int((D * np.roll(D, g, axis=tuple(range(D.ndim)))).sum())
        if c != (k if not any(g) else lam): return False
    return True

def to_UV(r, D):
    """array indexed by (U coords as prime-power cyclic parts) + (V index)."""
    fac = r.fac
    parts = []                                  # per factor: list of (q, inU)
    for a in fac:
        parts.append([(p ** e, p in r.pu) for p, e in core.factorize(a).items()])
    Uq = [q for pr in parts for q, u in pr if u]; Vq = [q for pr in parts for q, u in pr if not u]
    A = np.zeros(Uq + [math.prod(Vq)], dtype=np.int64)
    for x in itertools.product(*[range(a) for a in fac]):
        uc, vc = [], []
        for xi, pr in zip(x, parts):
            for q, u in pr: (uc if u else vc).append(xi % q)
        vi = 0
        for xi, q in zip(vc, Vq): vi = vi * q + xi
        A[tuple(uc) + (vi,)] = D[x]
    return Uq, A

def subgroups(qs, p, order):
    """all subgroups of prod Z_qs (a p-group) of the given order, as frozensets of tuples."""
    els = list(itertools.product(*[range(q) for q in qs]))
    add = lambda x, y: tuple((a + b) % q for a, b, q in zip(x, y, qs))
    zero = tuple(0 for _ in qs)
    def close(S, g):
        T = set(S); h = g
        while h not in S:
            T |= {add(h, s) for s in S}
            h = add(h, g)
        return frozenset(T)
    level = {frozenset([zero])}; out = set()
    seen = set(level)
    while level:
        nxt = set()
        for S in level:
            if len(S) == order: out.add(S); continue
            for g in els:
                if g in S: continue
                T = close(S, g)
                if len(T) <= order and T not in seen: seen.add(T); nxt.add(T)
        level = nxt
    return out

def chars_eval(Uq, A):
    """F[chi, c] = sum_u A[u, c] conj? -> use chi(u) = exp(2 pi i <chi,u>/q): fftn gives exp(-2 pi i ...), the
    conjugate character; modulus and support are the same, roots of unity conjugate."""
    return np.fft.fftn(A, axes=tuple(range(len(Uq))))

def check_set(r, D, Bmax=30000):
    res = collections.Counter()
    Uq, A = to_UV(r, D)
    nU = len(Uq); m = r.m
    t = A.reshape(-1, A.shape[-1]).sum(axis=0)
    if t.sum() < 0: A = -A; t = -t
    res['T'] = int(any(sorted(t.tolist()) == sorted(r.fibre_sums(tau, d)) for tau, d in r.taus))
    F = chars_eval(Uq, A)
    els = list(itertools.product(*[range(q) for q in Uq]))
    owner = {}
    for chi in els[1:]:
        mod = np.abs(F[chi]); nz = np.nonzero(mod > 0.5)[0]
        if len(nz) != 1 or abs(mod[nz[0]] - m) > 1e-6: res['spikefail'] += 1
        else: owner[chi] = int(nz[0])
    res['chars'] = len(els) - 1
    # rule B congruence, one prime U only
    if len(r.pu) == 1 and res['spikefail'] == 0:
        p = r.pu[0]; a = core.factorize(m)[p]; pa = p ** a; mprime = m // pa
        if math.prod(Uq) >= pa * p and all(x % pa == 0 for x in t):
            Bs = subgroups(tuple(Uq), p, pa * p)
            res['B_subgroups'] = len(Bs)
            for B in list(Bs)[:Bmax]:
                pts = [x for x in B if any(x) and all((p * xi) % q == 0 for xi, q in zip(x, Uq))]
                for c in range(A.shape[-1]):
                    acc = 0
                    for x in pts:          # each point counted p-1 times (its generators); divide below
                        if owner[x] != c: continue
                        rho = F[x][c] / m
                        eps = 1 if p == 2 else int(round((rho ** p).real))
                        acc += mprime * eps
                    if acc % (p - 1 if p > 2 else 1): res['Bodd'] += 1
                    acc //= (p - 1 if p > 2 else 1)
                    if (acc - t[c] // pa) % p: res['Bfail'] += 1
                    else: res['Bok'] += 1
    # M1 premise on fibres of 1 - D and 1 + D
    for sg in (1, -1):
        mu = r.v - 2 * sg * int(t.sum()) + r.lam
        for c in range(A.shape[-1]):
            x = 1 - sg * A[..., c]
            if x.sum() == m:
                supp = [u for u in els if x[u] != 0]
                vals = set(int(x[u]) for u in supp)
                diffs = {tuple((a - b) % q for a, b, q in zip(u, supp[0], Uq)) for u in supp}
                # coset: differences from one point form a subgroup of order len(supp)
                closed = all(tuple((a + b) % q for a, b, q in zip(g, h, Uq)) in diffs for g in diffs for h in diffs)
                res['M1fibre'] += 1
                if not (closed and len(vals) == 1 and len(supp) * vals.pop() == m): res['M1notcoset'] += 1
                if mu < m: res['M1mufail'] += 1
    # Z2 types (odd single prime, m odd), exact mod 2
    if len(r.pu) == 1 and r.pu[0] != 2 and m % 2 == 1 and res['spikefail'] == 0:
        for c in range(A.shape[-1]):
            Z = [u for u in els if A[u + (c,)] == 0]
            for chi in els[1:]:
                d = math.lcm(*[q // math.gcd(q, x) for q, x in zip(Uq, chi)])
                R = core.red_table(d); rem = 0
                E = math.lcm(*Uq)
                for u in Z: rem ^= R[(sum(ci * ui * (E // q) for ci, ui, q in zip(chi, u, Uq)) % E) // (E // d)]
                inS = owner[chi] == c
                if (rem == 0) == inS: res['Z2fail'] += 1
                elif inS and rem not in set(R): res['Z2fail'] += 1
                else: res['Z2ok'] += 1
    return res

if __name__ == '__main__':
    tot = collections.Counter()
    for path in sorted(glob.glob(OBJ + '/O*.txt'), key=lambda s: int(re.findall(r'O(\d+)', s)[-1])):
        L = load(path)
        if L is None: tot['unparsed'] += 1; continue
        fac, v, k, lam, D = L
        if v > 520: tot['big'] += 1; continue
        r = core.Row(v, k, lam, fac)
        if not r.H: tot['notH'] += 1; continue
        if not is_sds(D, k, lam): print('NOT SDS', path); tot['notsds'] += 1; continue
        res = check_set(r, D)
        tot['H'] += 1
        bad = {kk: vv for kk, vv in res.items() if kk in ('spikefail', 'Bfail', 'Bodd', 'M1notcoset', 'M1mufail', 'Z2fail') and vv} 
        if not res['T'] or bad: print('PROBLEM', path.split('/')[-1], (v, k, lam, fac), dict(res), flush=True)
        else: print('ok', path.split('/')[-1], (v, k, lam, fac), dict(res), flush=True)
        for kk, vv in res.items(): tot[kk] += vv
        if sys.argv[1:] == ['broken'] and len(r.pu) == 1:
            D2 = D.copy(); idx = tuple(np.argwhere(D2 == 0)[0]) if (D2 == 0).any() else tuple(np.argwhere(D2 != 0)[0])
            D2[idx] = 1 if D2[idx] == 0 else -D2[idx]
            r2 = core.Row(v, k + (1 if D[idx] == 0 else 0), lam, fac)
            print('   broken: is_sds', is_sds(D2, int(np.abs(D2).sum()), lam), 'struct', dict(check_set(r, D2)) if r.H else None, flush=True)
    print(sorted(tot.items()))
