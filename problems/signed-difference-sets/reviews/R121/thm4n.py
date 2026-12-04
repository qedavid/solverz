"""4ndrxxs' norm_cofactor_through_thirty: p prime, p | v, k - lam = p*s, p does not divide s, 1 <= s <= 30
=> SDS exists iff s = 1, v = p, k = p - 1, lam = -1, p != 2. Scan every row of our instances.csv and Johnson's sets."""
import csv, os, re, json, collections, sys
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def hyp(v, k, lam):
    """list of (p, s) meeting the hypotheses"""
    n = k - lam; res = []
    for p in primes(v):
        if n > 0 and n % p == 0:
            s = n // p
            if s % p != 0 and 1 <= s <= 30: res.append((p, s))
    return res
def paley(v, k, lam, p, s): return s == 1 and v == p and k == p - 1 and lam == -1 and p != 2
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),')
rows = list(csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8')))
c = collections.Counter(); bad = []; out = []
for r in rows:
    v, k, lam = map(int, KEY.match(r['key']).groups()); h = hyp(v, k, lam)
    if not h: continue
    pal = any(paley(v, k, lam, p, s) for p, s in h)
    c[(r['status'], 'paley' if pal else 'claimed-none', r['source'].split('@')[0])] += 1
    out.append([r['id'], r['key'], r['status'], r['source'], r['solution'], ';'.join('p=%d,s=%d' % x for x in h), 'exists-by-thm' if pal else 'none-by-thm'])
    if (r['status'] == 'exists') != pal: 
        if r['status'] != 'open': bad.append((r['id'], r['key'], r['status'], r['source'], h))
w = csv.writer(open(os.path.join(D, '4ndrxxs-thm-rows.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['id', 'key', 'our_status', 'source', 'solution', 'hyp(p,s)', 'their_theorem_says']); w.writerows(out)
for x in sorted(c.items()): print(x)
print('CONTRADICTIONS with our table:', bad[:20], len(bad))
# Johnson sets
J = os.path.join(P, 'scratch', 'johnson', 'raw', 'data', 'sds-2026-11-v1.1')
cand = [f for f in os.listdir(J)]; print(cand)
S = json.load(open(os.path.join(J, 'sets.json'), encoding='utf-8'))
S = S['sets'] if 'sets' in S else S
hit = [(key, hyp(*map(int, KEY.match(key).groups()))) for key in S if hyp(*map(int, KEY.match(key).groups()))]
print('Johnson sets:', len(S), 'meeting the hypotheses:', hit)
J18 = {r['key'] for r in csv.DictReader(open(os.path.join(J, 'classification.csv'), encoding='utf-8')) if '4ndrxxs' in r['novelty']}
for o in out:
    if o[2] == 'open': print(o[0], o[1], o[5], 'in Johnson-4ndrxxs list' if o[1] in J18 else 'NOT in Johnson 4ndrxxs list')
