"""Lane 5: recount B.3's count of cases not settled here to which Theorem 9.8(c) applies (26 = 6 + 18 + 2)."""
import csv, re, sys, collections
from math import gcd
from functools import reduce
D = sys.argv[1]
rows = list(csv.DictReader(open(D + '/cases.tsv', encoding='utf-8'), delimiter='\t'))
bykey = {x['key']: x for x in rows}
def sc2(e):
    s, x = set(), 1 % e
    while x not in s:
        s.add(x); x = 2 * x % e
    return (e - 1) % e in s
out = collections.Counter(); ex = []
for x in rows:
    if x['census'] != 'not-settled':
        continue
    m = re.match(r'SDS\((\d+),(-?\d+),(-?\d+),\[(.*)\]\)', x['key'])
    v, k, l = map(int, m.groups()[:3]); inv = list(map(int, m.group(4).split(',')))
    n = k - l
    if v % 2 or (v // 2) % 2 == 0 or l % 2 or (k + l) % 4 or n % 4:
        continue
    kinv = inv[:-1] + [inv[-1] // 2]
    kinv = [f for f in kinv if f > 1]
    e = reduce(lambda a, b: a * b // gcd(a, b), kinv)
    if not sc2(e):
        continue
    zk = 'SDS(%d,%d,%d,[%s])' % (v // 2, (k + l) // 4, l // 2, ','.join(map(str, kinv)))
    z = bykey.get(zk)
    st = (z['status'], z['census']) if z else ('not in table', '')
    out[st] += 1
    ex.append((x['key'], zk, st))
print(sum(out.values()), out)
for e in ex:
    print(e)
