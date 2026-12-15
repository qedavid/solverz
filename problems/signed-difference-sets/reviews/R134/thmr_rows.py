"""R134: independent re-check of Theorem R (adic.md 2.5) on status.tsv. Reads the table read-only; parameters only
from (v, k, lambda); own factorisation, orders, class numbers (forms and Dirichlet) and class order of the prime
above 2 (composition of forms). Also: Lemma Q and Turyn (notes.md s.2) per parameter set, OU's threshold per group,
and the number of abelian groups of order w against the rows of the table.
usage: python thmr_rows.py <status.tsv>"""
import sys, csv, math
from collections import defaultdict
from r134nt import *

def partitions(n):
    p = [1] + [0] * n
    for k in range(1, n + 1):
        for i in range(k, n + 1): p[i] += p[i - k]
    return p[n]

def params(v, k, lam):
    w, n, m = v // 2, k - lam, lam // 2
    t = (n.bit_length() - 1) // 2
    assert v % 2 == 0 and lam % 2 == 0 and n == 4 ** t and k * (k - 1) == lam * (v - 1)
    R = 2 ** t
    mp, mm = math.gcd(m, R + 1), math.gcd(m, R - 1)
    assert mp * mm == m
    D0, D1 = (k + R) // 2, (k - R) // 2
    assert D0 % mp == 0 and D1 % mm == 0
    w0, w1 = D0 // mp, D1 // mm
    assert w0 * w1 == w and math.gcd(D0, D1) == 1
    return dict(t=t, n=n, m=m, w=w, R=R, mp=mp, mm=mm, w0=w0, w1=w1, D0=D0, D1=D1)

def cl(q):
    o = order(2, q); c = 0
    while o % 2 == 0: o //= 2; c += 1
    return c

def lemma_q(P):
    """None if Lemma Q (with Turyn) passes, else the reason"""
    f0, f1 = factor(P['w0']), factor(P['w1'])
    classes = defaultdict(lambda: [1, set()])
    for side, f in ((0, f0), (1, f1)):
        for q, e in f.items():
            c = cl(q)
            if c >= 1: classes[c][0] *= q ** e; classes[c][1].add(side)
    for c, (qj, sides) in classes.items():
        if len(sides) == 2: return f'class {c} mixes w0 and w1'
        if sides == {1} and P['mm'] * P['w1'] + P['R'] * qj > P['w']: return f'class {c} in H1, q={qj}'
        if sides == {0} and qj * P['R'] > P['mp'] * P['w0']: return f'class {c} in H0, q={qj}'
    return None

def thm_r(P, cache):
    """list of (p, side, index g, sc, class order or None, h) for primes passing the size condition"""
    out = []
    for side, ww in ((0, P['w0']), (1, P['w1'])):
        for p in factor(ww):
            big = p * P['R'] > P['mp'] * P['w0'] if side == 0 else P['mm'] * P['w1'] + P['R'] * p > P['w']
            if not big: continue
            o = order(2, p); g = (p - 1) // o
            sc = o % 2 == 0 and pow(2, o // 2, p) == p - 1
            co = h = None
            if g == 2 and not sc:
                if p not in cache:
                    cache[p] = (class_order_prime_over_2(p), class_number_forms(-p), class_number_dirichlet(p))
                co, h, h2 = cache[p]
                assert h == h2 and h % co == 0 and p % 8 == 7
                assert least_primitive_norm_exp(p, 2 * P['t'] + 2) == (co if co <= 2 * P['t'] + 2 else None)
            out.append((p, side, g, sc, co, h))
    return out

def exp_of(Hs):
    e = 1
    for part in Hs.split(' x '):
        z = int(part.strip()[1:]); e = e * z // math.gcd(e, z)
    return e

rows = list(csv.DictReader(open(sys.argv[1], encoding='utf-8'), delimiter='\t'))
by_set = defaultdict(list)
for r in rows: by_set[(int(r['v']), int(r['k']), int(r['lam']))].append(r)
cache = {}; closed_rows = 0
print('Theorem R with an index-2 non-sc prime, rigid (class order of the prime over 2 > t), on non-DEAD rows:')
for key in sorted(by_set, key=lambda x: (x[0].bit_length(), x)):
    rs = by_set[key]
    if all(r['status'] == 'DEAD' for r in rs): continue
    P = params(*key)
    hits = thm_r(P, cache)
    rig = [x for x in hits if x[2] == 2 and not x[3] and x[4] > P['t']]
    nonrig = [x for x in hits if x[2] == 2 and not x[3] and x[4] <= P['t']]
    if not rig and not nonrig: continue
    ngroups = 1
    for q, e in factor(P['w']).items(): ngroups *= partitions(e)
    st = [r['status'] for r in rs]
    print(f"t={P['t']} {key} m={P['m']} m+={P['mp']} m-={P['mm']} w0={P['w0']}={factor(P['w0'])} "
          f"w1={P['w1']}={factor(P['w1'])}")
    for (p, side, g, sc, co, h) in rig + nonrig:
        thr = (P['mp'] * P['w0']) / P['R'] if side == 0 else (P['w'] - P['mm'] * P['w1']) / P['R']
        print(f"   p={p} in w{side}: p {'>' if side == 0 else '> (w - m- w1)/2^t ='} {thr:.2f}; ord_p(2)={order(2, p)} "
              f"index={g} p%8={p % 8} h(-p)={h} ord[prime over 2]={co} -> {'RIGID' if co > P['t'] else 'not rigid'}")
    print(f"   abelian groups of order w: {ngroups}; table rows: {len(rs)} statuses {st}; LemmaQ: {lemma_q(P)}")
    M = max((P['n'] + P['R']) // 2, P['m']); Mc = max((P['n'] + P['R']) // 2, P['w'] - P['n'] - P['m'])
    for r in rs:
        o = order(2, exp_of(r['H']))
        print(f"   {r['H']}: status {r['status']}, ord_exp(2)={o} (table {r['ordexp']}), OU applies: "
              f"{o > M} / complement {o > Mc}; cert '{r['cert']}'; pub '{r['pub']}'")
    if rig: closed_rows += sum(r['status'] == 'OPEN' for r in rs)
print('OPEN rows closed by a rigid index-2 prime:', closed_rows)
