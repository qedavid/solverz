"""(1) Translate lemma on every true multiplier group and its 1- and 2-generated subgroups.
(2) Per (set, t): Theorem A (a/b/c with M_t; with B_t) versus ours (P2 sec. 6 on G itself):
mcfarland, exempt (H = G), defectmult (best n1), ramified + rem:ramified."""
import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
import math, itertools
import numpy as np
from collections import Counter
import thm, run, exhaust
from dp import only_monomial
thm.monomial_only_brute = only_monomial

def powmod_set(p, m): return thm.powers_mod(p, m)

def ours(S, t):
    v, e, n = S.v, S.e, S.n; f = thm.factor(n); mu = v - 2 * S.s + S.lam
    tags = []
    pw_e = lambda p: (t % e) in powmod_set(p, e)
    if math.gcd(v, n) == 1:
        if all(pw_e(p) for p in f): tags.append('mcfarland')
        elif all(pw_e(p) or (thm.selfconj(p, e) and a % 2 == 0) for p, a in f.items()): tags.append('exempt')
    n1 = 1
    for p, a in f.items():
        if v % p and pw_e(p): n1 *= p ** a
    if n1 > mu: tags.append('defectmult')
    for q, E in f.items():
        if thm.vq(v, q) != 1: continue
        vp = v // q
        if (t % vp if vp > 1 else 0) not in powmod_set(q, vp): continue
        base = q ** (E - 1)
        best = base
        for r, er in f.items():
            if r != q and v % r and pw_e(r): best = max(best, base * r ** er)
        if best > mu: tags.append('ramified'); break
    return tags

def mult_group(S):
    gt = {}
    for t in thm.units(S.e):
        if t == 1: continue
        F = S.F(t).ravel(); nz = np.nonzero(F)[0]
        if len(nz) == 1 and F[nz[0]] == S.n: gt[t] = tuple(int(c) for c in S.idx[nz[0]])
    return gt

def fixed_exists(S, gt, group):
    ok = np.ones(len(S.idx), dtype=bool)
    for t in group:
        if t == 1 % S.e: continue
        lhs = (S.idx * (1 - t)) % np.array(S.ms)
        ok &= np.all(lhs == np.array(gt[t]), axis=1)
    return bool(ok.any())

def lemma(S, gt, A, st, viol, name):
    two = 2 ** thm.vq(S.e, 2)
    img = {t % two for t in A} if two > 1 else {0}
    cyc = two == 1 or any(len(run.group_gen([t], two)) == len(img) for t in img)
    cop = math.gcd(math.gcd(S.P, S.N), S.v) == 1
    fix = A if (cop or cyc) else {t for t in A if t % 4 == 1}
    key = 'cop' if cop else ('cyc' if cyc else 'restricted')
    st['lemma_' + key] += 1
    if not fixed_exists(S, gt, fix): viol.append((name, sorted(A)[:6], 'translate lemma fails (%s)' % key))
    if key == 'restricted' and not fixed_exists(S, gt, A): st['restricted_needed'] += 1

def process(S, name, st, viol, both):
    gt = mult_group(S)
    units = set(gt) | {1 % S.e}
    gens = sorted(gt)
    subgroups = {frozenset(units)}
    for a in gens: subgroups.add(frozenset(run.group_gen([a], S.e)))
    if len(gens) <= 40:
        for a, b in itertools.combinations(gens, 2): subgroups.add(frozenset(run.group_gen([a, b], S.e)))
    for A in subgroups:
        if len(A) > 1: lemma(S, gt, A, st, viol, name)
    for t in thm.units(S.e):
        if t == 1: continue
        M = S.Mt(t); B = S.Bt(t)
        cA = thm.clauses(S, M); cR = thm.clauses(S, B) if B != M else cA
        o = ours(S, t)
        jA = bool(cA or cR)
        st['pairs'] += 1
        if jA and not o:
            why = []
            if cA and 'a' in cA:
                n1 = 1
                for p, a in thm.factor(S.n).items():
                    if S.v % p and (t % S.e) in thm.powers_mod(p, S.e): n1 *= p ** a
                why.append('a:' + ('beta<mu' if M > S.beta and M <= S.v - 2 * S.s + S.lam else 'modulus'))
            why += ['b'] if 'b' in cA else []
            why += ['c'] if 'c' in cA else []
            why += ['R'] if not cA and cR else []
            for w in why: st['A_only_' + w] += 1
            st['A_only'] += 1
            both.append((name, t, cA, cR, S.v, S.k, S.lam, S.s, M, B, S.beta, S.v - 2 * S.s + S.lam))
        elif o and not jA:
            st['ours_only'] += 1; viol.append((name, t, 'ours fires, Theorem A does not: %s' % o))
        elif o and jA: st['both'] += 1

if __name__ == '__main__':
    which = sys.argv[1]; st = Counter(); viol = []; both = []
    if which in ('objects', 'johnson'):
        items = run.load_objects(sys.argv[2]) if which == 'objects' else run.load_johnson(sys.argv[2])
        for name, ms, D, info in items:
            S = thm.SDS(ms, D)
            if not S.ok or S.n <= 0: continue
            st['sets'] += 1; process(S, os.path.basename(str(name)), st, viol, both)
    else:
        for ms in exhaust.groups(int(sys.argv[2])):
            for row in exhaust.enum(ms):
                S = thm.SDS(ms, row.reshape(ms)); st['sets'] += 1
                process(S, '%s:%s' % (ms, ''.join('+-0'[{1: 0, -1: 1, 0: 2}[int(x)]] for x in row)), st, viol, both)
    print(dict(st)); print('violations/notes', len(viol))
    for x in viol[:20]: print(x)
    import json
    json.dump(both, open('A_only_%s.json' % which, 'w'), default=str)
    for x in both[:12]: print(x)
