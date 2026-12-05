"""Gokanakonda's Theorem (coefficient congruence): prime p | n, p not | v, p^j = -1 mod exp(G) for some j,
0 < k < v  =>  no SDS. Apply to every row of our table (exp(G) = last invariant factor) and Johnson's sets."""
import os, re, csv, json, math, collections
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def selfconj(p, E):
    if E <= 2: return E == 2 or E == 1  # -1 = 1 mod 2
    x = p % E
    for _ in range(E):
        if x == E - 1: return True
        x = x * p % E
    return False
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')
def applies(key):
    v, k, l, ms = KEY.match(key).groups(); v, k, l = int(v), int(k), int(l); ms = [int(m) for m in ms.split(',')]
    E = ms[-1]; assert all(E % m == 0 for m in ms)
    n = k - l
    if not (0 < k < v) or n == 0: return []
    return [p for p in primes(abs(n)) if v % p and selfconj(p, E)]
rows = list(csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8')))
c = collections.Counter(); zc = collections.Counter()
for r in rows:
    ps = applies(r['key'])
    if ps:
        c[(r['status'], r['source'].split('@')[0])] += 1
        if r['solution']: zc[r['solution']] += 1
print(dict(c)); print(dict(zc.most_common(12)))
S = json.load(open(os.path.join(P, 'scratch/johnson/raw/data/sds-2026-11-v1.1/sets.json'), encoding='utf-8')); S = S.get('sets', S)
print('Johnson sets hit:', [k for k in S if applies(k)])
print('our exists rows hit:', [(r['id'], r['key']) for r in rows if r['status'] == 'exists' and applies(r['key'])])
# known positive control: (40,13,4) Singer in Z40 must not be hit; in [2,2,10] it is
print('control', applies('SDS(40,13,4,[40])'), applies('SDS(40,13,4,[2,2,10])'), applies('SDS(3,3,-1,[3])'))
