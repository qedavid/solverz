import csv, re, math, sys
R = sys.argv[1]; c = 0; tot = 0; ex = []
for row in csv.DictReader(open(R + '/instances.csv', encoding='utf-8')):
    m = re.match(r'^SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)$', row['key'])
    v, k, lam = int(m.group(1)), int(m.group(2)), int(m.group(3)); n = k - lam
    s2 = k + lam * (v - 1)
    if n <= 0 or s2 < 0: continue
    s = math.isqrt(s2)
    if s * s != s2 or s > k or (k - s) % 2 or math.gcd(v, n) != 1: continue
    tot += 1
    beta = lam + min(k, v - s) - s
    if n <= beta: c += 1; ex.append((row['id'], row['key'], n, beta))
print('coprime rows', tot, 'with n <= beta', c, ex[:5])
