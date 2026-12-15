"""Lane 5: recount Section 10.5 and Table 7 from cases.tsv with an independent classifier.

Usage: python types.py <path to papers/P2/data>
"""
import csv, collections, math, re, sys
from functools import reduce

D = sys.argv[1]
rows = list(csv.DictReader(open(D + '/cases.tsv', encoding='utf-8'), delimiter='\t'))
ns = [x for x in rows if x['census'] == 'not-settled']


def parse(k):
    m = re.match(r'SDS\((\d+),(-?\d+),(-?\d+),\[(.*)\]\)', k)
    v, kk, l = map(int, m.groups()[:3])
    inv = list(map(int, m.group(4).split(',')))
    return v, kk, l, inv


def pf(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def subgroup(q, w):
    s, x = set(), 1 % w
    while x not in s:
        s.add(x)
        x = x * q % w
    return s


def selfconj(q, w):
    return (w - 1) % w in subgroup(q % w, w)


def lcm(a, b):
    return a * b // math.gcd(a, b)


def sylow_cyclic(inv, p):
    return sum(1 for m in inv if m % p == 0) <= 1


def classify(v, k, l, inv):
    n = k - l
    g = math.gcd(v, n)
    e = reduce(lcm, inv)
    if g == 1:
        qs = list(pf(n))
        inter = None
        for q in qs:
            s = subgroup(q % e, e)
            inter = s if inter is None else inter & s
        if inter is None or inter == {1 % e}:
            sub = 'q=1' if any(q % e == 1 for q in qs) else 'meet'
            return 'trivial multiplier group', sub
        divs = [w for w in range(3, e + 1) if e % w == 0]
        sc = [q for q in qs if any(selfconj(q, w) for w in divs)]
        if not sc:
            return 'no self-conjugate prime', None
        if all(pf(n)[q] % 2 == 0 for q in sc):
            return 'self-conjugate, even exponents', None
        return 'self-conjugate, odd exponent', None
    ps = list(pf(g))
    if len(ps) >= 2:
        return 'two primes divide gcd', None
    p = ps[0]
    ex = pf(n)[p]
    if ex == 1:
        return 'p||n', None
    if ex == 2:
        return ('p2||n, Sylow cyclic' if sylow_cyclic(inv, p) else 'p2||n, Sylow not cyclic'), None
    if ex % 2 == 0:
        return 'p2b||n, b>=2', None
    return 'pe||n, e>=3 odd', None


T = collections.defaultdict(lambda: [0, 0, 0, None])
sub = collections.Counter()
for x in ns:
    v, k, l, inv = parse(x['key'])
    t, s = classify(v, k, l, inv)
    if s:
        sub[s] += 1
    r = T[t]
    r[0] += 1
    r[1] += len(inv) == 1
    r[2] += x['claims'] == ''
    key = (v, k)
    if r[3] is None or key < r[3][0]:
        r[3] = (key, x['key'])
for t, r in T.items():
    print(f'{t:35s} {r[0]:5d} {r[1]:5d} {r[2]:5d} {r[3][1]}')
print('trivial split', sub)
print('param sets', len({parse(x['key'])[:3] for x in ns}), 'max v', max(parse(x['key'])[0] for x in ns))
print('cyclic', sum(len(parse(x['key'])[3]) == 1 for x in ns), 'noncyclic', sum(len(parse(x['key'])[3]) > 1 for x in ns))
print('n square', sum(math.isqrt(parse(x['key'])[1] - parse(x['key'])[2]) ** 2 == parse(x['key'])[1] - parse(x['key'])[2] for x in ns))
# p-groups with n a power of p
cnt = 0
for x in ns:
    v, k, l, inv = parse(x['key'])
    a, b = pf(v), pf(k - l)
    if len(a) == 1 and list(b) == list(a):
        cnt += 1
print('p-group, n power of p', cnt)
# two primes divide gcd, all v2.0-open cases: settled (ours) count
rr = [x for x in rows if x['gordon_v2.0'] == 'Open']
c = collections.Counter()
for x in rr:
    v, k, l, inv = parse(x['key'])
    if len(pf(math.gcd(v, k - l))) >= 2:
        c[x['census']] += 1
print('two primes in gcd among v2.0 open, by census', c)
# 15 smallest
sm = sorted(ns, key=lambda x: (parse(x['key'])[0], parse(x['key'])[1]))[:17]
for x in sm:
    print(x['id'], x['key'], x['claims'])
