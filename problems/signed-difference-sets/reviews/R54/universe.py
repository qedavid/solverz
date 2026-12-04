# universe.py: the (M, n) lists the round's `none` rows rest on (A2/A3/A4: every m | exp G, m > 1), with strata.
import csv, re, math, collections, json, sys
import xeng as X
RES = '../../ideator/2026-11-15-ant/results.tsv'
def parse_key(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return [int(x) for x in m.group(4).split(',')], int(m.group(2)), int(m.group(3))
rows = list(csv.reader(open(RES, encoding='utf-8'), delimiter='\t'))[1:]
pairs = collections.defaultdict(lambda: dict(rows=[], new=0))
for r in rows:
    if r[1] != 'none': continue
    ideas = set(re.findall(r'A\d', r[2]))
    if not (ideas & {'A2', 'A3', 'A4'}): continue
    inv, k, lam = parse_key(r[4]); n = k - lam; E = math.lcm(*inv)
    new = r[7] not in ('none', 'set')
    for m in range(2, E + 1):
        if E % m == 0:
            p = pairs[(m, n)]; p['rows'].append(r[0]); p['new'] += new
out = []
for (M, n), p in sorted(pairs.items()):
    d = X.euler_phi(M)
    # their descent: the largest cyclic subgroup of the decomposition group
    Tp = set(X.units(M))
    for q in X.prime_factors(n):
        Mq = M
        while Mq % q == 0: Mq //= q
        gen = {pow(q, e, Mq) for e in range(X.mult_order(q, Mq))} if Mq > 1 else {0}
        Tp = {t for t in Tp if Mq == 1 or t % Mq in gen}
    r = max(X.mult_order(t, M) for t in Tp)
    split = 0; ram = 0; nid = 1
    for q in X.prime_factors(n):
        Mq = M; b = 0
        while Mq % q == 0: Mq //= q; b += 1
        if b: ram = 1
        f = X.mult_order(q, Mq); g = X.euler_phi(Mq) // f
        selfc = Mq <= 2 or any(pow(q, e, Mq) == Mq - 1 for e in range(f))
        tot = X.valuation(n, q) * X.euler_phi(q ** b)
        if not selfc: split = 1; nid *= (tot + 1) ** (g // 2)
    out.append(dict(M=M, n=n, d=d, rank_their=d // r, rank_H=d // len(Tp), ram=ram, split=split, ideals=nid, nrows=len(p['rows']), new=p['new'], rows=p['rows'][:6]))
json.dump(out, open('universe.json', 'w'))
print(len(out), 'pairs')
c = collections.Counter()
for o in out:
    rk = o['rank_their']; rb = '1-2' if rk <= 2 else '3-4' if rk <= 4 else '5-8' if rk <= 8 else '9-16' if rk <= 16 else '17-44' if rk <= 44 else '>44'
    c[(rb, 'ram' if o['ram'] else 'unram', 'split' if o['split'] else 'inert', 'M>24' if o['M'] > 24 else 'M<=24')] += 1
for k, v in sorted(c.items()): print(k, v)
