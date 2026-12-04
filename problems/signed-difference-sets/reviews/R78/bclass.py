"""Class check for the 21 Angle 2 kills: shape, I, F, eps, B3's twist condition, n vs 4|V|. Own code."""
import csv, re, math
from rowcheck import ROOT, fac, analyse
from twist import selfconj
ids = "N3981 N3982 N3997 N3998 N6452 N10803 N13189 N60343 N60380 N4503 N4527 N7700 N20826 N20970 N25448 N61807 N13219 N25493 N25494 N25503 N25504".split()
rows = {x['id']: x for x in csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8'))}
for i in ids:
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', rows[i]['key'])
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); fs = [int(t) for t in m[4].split(',')]
    n = k - lam; ps = list(fac(math.gcd(v, n)))
    assert len(ps) == 1
    p = ps[0]; r = analyse(v, k, lam, fs, p)
    m1 = 1
    for q, e in fac(r['w']).items():
        if (p - 1) % q == 0: m1 *= q ** e
    rt = math.isqrt(n); sq = rt * rt == n; sqp = math.isqrt(n // p) ** 2 == n // p
    cls = ('B1 p=2 F=2' if p == 2 and r['a'] >= 2 and r['F'] == 2 and r['vpn'] % 2 == 0 else
           'B2/B3 p odd a=1 I=all' if p > 2 and r['a'] == 1 and len(r['I']) == p - 1 else 'OTHER')
    print(i, rows[i]['key'], rows[i]['status'], 'p=%d a=%d V=%s |V|=%d w=%d n=%d n1=%d' % (p, r['a'], r['Vf'], r['V'], r['w'], n, r['n1']),
          cls, 'n square' if sq else 'n NOT square', ('m1=%d selfconj=%s' % (m1, selfconj(p, m1))) if p > 2 else '',
          'n>4|V|' if n > 4 * r['V'] else 'n<=4|V|')
