# Independent recomputation of the cube rule over instances.csv (no ideator code imported).
import csv, re, sys
def factor(n):
    f = {}; q = 2
    while q * q <= n:
        while n % q == 0: f[q] = f.get(q, 0) + 1; n //= q
        q += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def v3(x):
    x = abs(x); c = 0
    while x % 3 == 0: x //= 3; c += 1
    return c
def reps(p):  # all (a,b) with a^2 - ab + b^2 = p
    B = 2 * int(p ** 0.5) + 2
    return [(a, b) for a in range(-B, B + 1) for b in range(-B, B + 1) if a * a - a * b + b * b == p]
if __name__ == '__main__':
    rows = list(csv.DictReader(open('instances.csv', encoding='utf-8')))
    kills = []; ws = {}
    for row in rows:
        m = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", row['key'])
        v, k, lam = int(m[1]), int(m[2]), int(m[3]); inv = [int(x) for x in m[4].split(',')]
        n = k - lam
        if n <= 0 or n % 3 == 0: continue
        f = factor(n)
        ones = [q for q in f if q % 3 == 1]
        if len(ones) != 1 or f[ones[0]] != 1: continue
        if any(e % 2 for q, e in f.items() if q % 3 == 2): continue
        p = ones[0]
        if p not in ws:
            R = reps(p); assert len(R) == 12, (p, R)
            W = {v3(a * b * (a - b)) for a, b in R}; assert len(W) == 1, (p, W)
            ws[p] = W.pop()
        w = ws[p]; r = sum(1 for d in inv if d % 3 == 0)
        if r >= 2 * w + 2: kills.append((row['id'], row['key'], row['status'], r, p, w))
    print('rows killed', len(kills))
    from collections import Counter
    print(Counter(t[2] for t in kills))
    print('exists among kills:', [t for t in kills if t[2] == 'exists'])
    open('scratch/refuter/lfam/table_cube_kills.tsv', 'w').write('\n'.join('\t'.join(map(str, t)) for t in kills) + '\n')
    ide = {l.split('\t')[0]: l.split('\t')[2] for l in open('scratch/ideator/2026-11-24-lfam/cube2_kills.tsv').read().splitlines()[1:]}
    mine = {t[0]: t[2] for t in kills}
    print('ideator-only', set(ide) - set(mine), 'mine-only', set(mine) - set(ide))
    print('open kills', sorted((t[0] for t in kills if t[2] == 'open'), key=lambda s: int(s[1:])))
    print('max w among hypothesis rows', max(ws.values()), 'p with w>=2:', sorted(p for p in ws if ws[p] >= 2)[:20])
