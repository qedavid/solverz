# Independent recomputation of the Angle 2 closed-form rules over instances.csv.
import csv, re, math, sys
sys.path.insert(0, 'scratch/refuter/lfam')
from table_cube import factor
def isprime(n): return n > 1 and all(n % q for q in range(2, math.isqrt(n) + 1))
def order(a, m):
    o, x = 1, a % m
    while x != 1: x = x * a % m; o += 1
    return o
out = []
for row in csv.DictReader(open('instances.csv', encoding='utf-8')):
    m = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", row['key'])
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); inv = [int(x) for x in m[4].split(',')]
    n = k - lam
    if not isprime(n) or n % 3 != 1 or v % n == 0: continue
    prim = [q ** e for d in inv for q, e in factor(d).items()]
    threes = [c for c in prim if c % 3 == 0]; rest = [c for c in prim if c % 3]
    if not threes or any(c != 3 for c in threes) or len(rest) != 1: continue
    r = rest[0]
    if not isprime(r) or r % 4 != 3 or r not in (7, 11, 19, 43, 67, 163): continue
    if order(n, r) != (r - 1) // 2: continue
    sols = [(x, y) for y in range(0, 2 * math.isqrt(n) + 2) for x in [math.isqrt(max(0, 4 * n - r * y * y))]
            if x * x + r * y * y == 4 * n]
    assert len(sols) == 1, (row['key'], sols)
    x, y = sols[0]; Fs = 3 ** len(threes)
    q3a = y % 3 != 0 and y > 2 and all(q % 3 == 2 for q in factor(y))
    q3b = x * x > 16 * Fs
    if q3a or q3b: out.append((row['id'], row['key'], row['status'], r, Fs, n, x, y, 'Q3a' * q3a + 'Q3b' * q3b))
for t in out: print(*t, sep='\t')
ide = {l.split('\t')[0]: l.split('\t')[8] for l in open('scratch/ideator/2026-11-24-lfam/pair_rows.tsv').read().splitlines()[1:] if l.split('\t')[8]}
mine = {t[0] for t in out}
print('kills', len(out), 'open', [t[0] for t in out if t[2] == 'open'], 'exists', [t[0] for t in out if t[2] == 'exists'])
print('ideator-only', set(ide) - mine, 'mine-only', mine - set(ide))
