"""Parameter level, over all rows of instances.csv: units t != 1 that Theorem A (a)/(b) makes multipliers
versus ours (thm:mcfarland, thm:exempt on G, thm:defectmult, thm:ramified + rem:ramified)."""
import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
import csv, re, math, itertools
from collections import Counter
import thm
R = sys.argv[1]
st = Counter(); ex = {}
def subsets(xs):
    for r in range(1, len(xs) + 1):
        yield from itertools.combinations(xs, r)
for row in csv.DictReader(open(R + '/instances.csv', encoding='utf-8')):
    m = re.match(r'^SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)$', row['key'])
    if not m or row['status'] != 'open': continue
    v, k, lam = int(m.group(1)), int(m.group(2)), int(m.group(3)); ms = [int(x) for x in m.group(4).split(',')]
    n = k - lam
    if n <= 0: continue
    s2 = k + lam * (v - 1)
    if s2 < 0: continue
    s = math.isqrt(s2)
    if s * s != s2 or s > k or (k - s) % 2: continue
    e = math.lcm(*ms); U = [t for t in range(2, e) if math.gcd(t, e) == 1]
    if not U: continue
    st['rows'] += 1
    beta = lam + min(k, v - s) - s; mu = v - 2 * s + lam
    f = thm.factor(n)
    good = {q: {t for t in U if thm.good(q, t, e)} for q in f}
    powe = {q: {t for t in U if t in thm.powers_mod(q, e)} for q in f}
    c = {q: q ** max(0, a - thm.vq(v, q)) for q, a in f.items()}
    A = set()
    for Q in subsets(list(f)):
        M = math.prod(c[q] for q in Q)
        if M > beta or (k == v and math.lcm(4, M) > beta):
            A |= set.intersection(*(good[q] for q in Q))
    if 1 > beta or (k == v and 4 > beta): A = set(U)
    O = set()
    if math.gcd(v, n) == 1:
        O |= set.intersection(*(powe[q] | ({t for t in U} if thm.selfconj(q, e) and f[q] % 2 == 0 else set()) for q in f))
    cop = [q for q in f if v % q]
    for Q in subsets(cop):
        if math.prod(q ** f[q] for q in Q) > mu: O |= set.intersection(*(powe[q] for q in Q))
    if 1 > mu: O = set(U)
    for q, E in f.items():
        if thm.vq(v, q) != 1: continue
        vp = v // q; base = q ** (E - 1)
        Tq = {t for t in U if (t % vp if vp > 1 else 0) in thm.powers_mod(q, vp)}
        if base > mu: O |= Tq
        for r in cop:
            if base * r ** f[r] > mu: O |= Tq & powe[r]
    extra = A - O; lost = O - A
    if extra: print(row['id'], row['key'], 'extra', len(extra), sorted(extra)[:6], 'beta', beta, 'mu', mu, 'n', n); st['rows_A_extra'] += 1; ex.setdefault('A_extra', (row['id'], row['key'], row['status'], sorted(extra)[:5], beta, mu))
    if lost:
        st['rows_ours_extra'] += 1; ex.setdefault('ours_extra', (row['id'], row['key'], sorted(lost)[:5], beta, mu))
    if extra and row['status'] not in ('exists',): st['rows_A_extra_status_' + row['status']] += 1
    if extra:
        # why: would (a) fire with beta replaced by mu, with our modulus rules?
        A_mu = set()
        for Q in subsets(list(f)):
            if math.prod(c[q] for q in Q) > mu: A_mu |= set.intersection(*(good[q] for q in Q))
        if extra - A_mu: st['rows_extra_from_beta'] += 1; ex.setdefault('beta', (row['id'], row['key'], beta, mu))
        if extra & A_mu: st['rows_extra_from_modulus'] += 1; ex.setdefault('modulus', (row['id'], row['key'], sorted(extra & A_mu)[:5], beta, mu))
print(dict(st))
for k_, x in ex.items(): print(k_, x)
