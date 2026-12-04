"""Spot-test 4ndrxxs' general lemmas (all s) on every exists row of our table and every Johnson set key:
valuation_one_coprime (p || n, p | v => p^2 does not divide v), abelian_cofactor_bound (v = p m, m > 1 => p < m),
abelian_linear_prime_bound (=> p < 2s), absolute_order_bound (n > 0 nonsquare => v <= n^2+n+1)."""
import os, re, csv, json, math, collections
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
src = open(os.path.join(D, 'thm4n.py'), encoding='utf-8').read().split('KEY = ')[0]; ns = {'__file__': os.path.join(D, 'thm4n.py')}; exec(src, ns)
primes = ns['primes']
keys = [(r['key'], 'ours:' + r['id']) for r in csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8')) if r['status'] == 'exists']
S = json.load(open(os.path.join(P, 'scratch/johnson/raw/data/sds-2026-11-v1.1/sets.json'), encoding='utf-8')); S = S.get('sets', S)
keys += [(k, 'johnson') for k in S]
bad = collections.Counter(); tested = collections.Counter(); ex = []
for key, src in keys:
    v, k, l = map(int, re.match(r'SDS\((\d+),(\d+),(-?\d+),', key).groups()); n = k - l
    if n > 0 and math.isqrt(n) ** 2 != n:
        tested['absolute'] += 1
        if v > n * n + n + 1: bad['absolute'] += 1; ex.append((key, src, 'absolute'))
    for p in primes(v):
        if n > 0 and n % p == 0 and (n // p) % p != 0:
            s = n // p; m = v // p; tested['p||n,p|v'] += 1
            if m > 1:
                if m % p == 0: bad['valuation'] += 1; ex.append((key, src, 'valuation', p))
                if not p < m: bad['cofactor'] += 1; ex.append((key, src, 'cofactor', p))
                if not p < 2 * s: bad['linear'] += 1; ex.append((key, src, 'linear', p, s))
print('tested', dict(tested), 'violations', dict(bad)); print(ex[:20])
