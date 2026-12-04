"""H89 refuter prep: cross-check kills.tsv / H89.tsv against instances.csv (worktree), check each killing
(H, q) is legitimate (H a quotient of G, q prime, q | n, q coprime to |H|), write tasks for indep89.rs:
`id v k lam q c s S target h d1,d2,..` per line. Usage: python prep.py <WT dir> <H89.tsv> <out tasks>"""
import csv, math, re, sys

WT, H89, OUT = sys.argv[1:4]

def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def is_prime(n):
    return n > 1 and all(n % p for p in range(2, math.isqrt(n) + 1))

def pparts(shape):
    """prime -> sorted (desc) list of exponents of the cyclic factors."""
    d = {}
    for m in shape:
        for p, e in factor(m).items():
            d.setdefault(p, []).append(e)
    return {p: sorted(es, reverse=True) for p, es in d.items()}

def is_quotient(H, G):
    hp, gp = pparts(H), pparts(G)
    for p, es in hp.items():
        ge = gp.get(p, [])
        if len(es) > len(ge) or any(a > b for a, b in zip(es, ge)):
            return False
    return True

KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')
inst = {}
with open(f'{WT}/instances.csv', newline='', encoding='utf-8') as fh:
    for r in csv.DictReader(fh):
        inst[r['id']] = r
kills = list(csv.DictReader(open(f'{WT}/scratch/p17/kills.tsv', encoding='utf-8'), delimiter='\t'))
h89 = {r['id']: r for r in csv.DictReader(open(H89, encoding='utf-8'), delimiter='\t')}
problems = []
if set(h89) != {r['id'] for r in kills}:
    problems.append(f'row sets differ: only H89 {sorted(set(h89) - {r["id"] for r in kills})}, only kills {sorted({r["id"] for r in kills} - set(h89))}')
with open(OUT, 'w') as out:
    for r in kills:
        i = r['id']
        row = inst.get(i)
        if row is None:
            problems.append(f'{i}: not in instances.csv'); continue
        if row['key'] != r['key'] or (i in h89 and h89[i]['key'] != r['key']):
            problems.append(f'{i}: key mismatch {row["key"]} / {r["key"]} / {h89.get(i, {}).get("key")}')
        if row['status'] != 'open':
            problems.append(f'{i}: status {row["status"]} in instances.csv')
        m = KEY.match(row['key'])
        v, k, lam = int(m[1]), int(m[2]), int(m[3])
        G = [int(x) for x in m[4].split(',')]
        H = [int(x) for x in r['H'].strip('[]').split(',')]
        h, q = math.prod(H), int(r['q'])
        n = k - lam
        tot = n + lam * v
        s = math.isqrt(tot) if tot >= 0 else -1
        bad = []
        if math.prod(G) != v: bad.append('|G| != v')
        if not is_quotient(H, G): bad.append('H not a quotient of G')
        if v % h: bad.append('|H| does not divide v')
        if not is_prime(q): bad.append('q not prime')
        if n % q: bad.append('q does not divide n')
        if math.gcd(q, h) != 1: bad.append('q divides |H|')
        if s < 0 or s * s != tot: bad.append('n + lam v not a square')
        if bad:
            problems.append(f'{i}: ' + ', '.join(bad))
        c = v // h
        out.write(f"{i} {v} {k} {lam} {q} {c} {s} {k + lam * (c - 1)} {lam * c} {h} {','.join(map(str, H))} {r['engine']} {r['P']} {r['f']} {math.gcd(v, n)}\n")
print(len(kills), 'kills;', len(problems), 'problems')
for p in problems:
    print(' ', p)
