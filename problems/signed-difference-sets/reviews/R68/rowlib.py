import csv, re, math
from check_rows import primes, selfconj, lcm
SRC = r"problems/signed-difference-sets/instances.csv"
def load():
    out = []
    for x in csv.DictReader(open(SRC, encoding='utf-8')):
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key'])
        v, k, l = int(m[1]), int(m[2]), int(m[3]); g = tuple(int(t) for t in m[4].split(','))
        out.append(dict(id=x['id'], key=x['key'], v=v, k=k, l=l, g=g, status=x['status']))
    return out
def in_class(x):
    n = x['k'] - x['l']; rn = math.isqrt(n)
    if n <= 0 or rn * rn != n: return False
    s2 = x['k'] + x['l'] * (x['v'] - 1)
    if math.isqrt(s2) ** 2 != s2: return False
    e = 1
    for t in x['g']: e = lcm(e, t)
    return all(selfconj(p, e) for p in primes(n))
