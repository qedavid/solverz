import csv, re, math, collections
ROOT = __import__('pathlib').Path(__file__).parents[3]
dead = {(3,29,16),(3,29,7),(3,37,16),(3,37,28),(3,37,7),(3,38,25),(3,43,13),(3,43,31),(3,47,16),(3,47,28),(3,47,7),(3,53,13),(3,53,16),(5,17,9),(3,23,13)}
c = collections.Counter(); rows = collections.defaultdict(list)
for row in csv.DictReader(open(ROOT / 'instances.csv', encoding='utf-8')):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)', row['key'])
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); grp = [int(x) for x in m[4].split(',')]; n = k - lam
    for p in (3, 5, 7):
        if v % (p*p) or v % p**3 == 0 or n % (p*p) or n % p**3 == 0: continue
        if sum(1 for g in grp if g % p == 0) != 2: continue
        Vf = [g // p if g % p == 0 else g for g in grp]; Vf = [g for g in Vf if g > 1]
        if len(Vf) != 1: continue
        key = (p, Vf[0], n // (p*p))
        if key in dead:
            s2 = n + lam * v; s = math.isqrt(s2)
            c[(key, row['status'])] += 1; rows[key].append((row['id'], v, k, lam, s if s*s == s2 else None, math.gcd(n // (p*p), v)))
for k in sorted(c): print(k, c[k])
print(sum(1 for k in c if k[1] == 'exists'), 'exists rows in dead triples')
print(sum(c[k] for k in c if k[1] == 'open'), 'open rows')
bad = [r for key in rows for r in rows[key] if r[4] is None or r[5] != 1]
print('rows with non-square s^2 or gcd(n\',v)>1:', bad)
