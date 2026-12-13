"""Lane 5: recount Table 11 (labels E / N of the searches on the cases not settled here), Section 10.4's search
numbers and the 114 / 138 caveats of Appendix B.3.

Usage: python table11.py <path to papers/P2/data>
"""
import csv, collections, sys, re, math

D = sys.argv[1]
r = {x['id']: x for x in csv.DictReader(open(D + '/cases.tsv', encoding='utf-8'), delimiter='\t')}
ns = {i for i, x in r.items() if x['census'] == 'not-settled'}
S = list(csv.DictReader(open(D + '/open/searches.tsv', encoding='utf-8'), delimiter='\t'))
best = {}
for x in S:
    i = x['id']
    if i not in ns:
        continue
    lab = 0 if x['kind'] == 'exhaustive' else 1 if x['output'] == 'none' else 2
    best[i] = min(best.get(i, 9), lab)


def g1(i):
    v, k, l = map(int, re.match(r'SDS\((\d+),(-?\d+),(-?\d+)', r[i]['key']).groups())
    return math.gcd(v, k - l) == 1


C = collections.Counter(); G = collections.Counter()
for i in ns:
    b = best.get(i, 3)
    C[b] += 1; G[b] += g1(i)
print('E, N (complete, float), N (stopped / set search), not searched:', [C[b] for b in range(4)])
print('  of them gcd(v,n) = 1:', [G[b] for b in range(4)])
E = [i for i, b in best.items() if b == 0]
print('searched', len(best), 'E', len(E), 'E with a Johnson claim', sum('johnson:' in r[i]['claims'] for i in E),
      'E open in every source', sum(r[i]['claims'] == '' for i in E))
ex = collections.defaultdict(list)
for x in S:
    if x['id'] in ns and x['kind'] == 'exhaustive':
        ex[x['id']].append(x)
rev = [i for i, xs in ex.items() if not any(re.search(r'Lean|published|Tan|\bC\d+', x['reduction']) for x in xs)]
one = [i for i, xs in ex.items() if all('no Review' in x['evidence'] for x in xs)]
print('E with a reduction on a review only', len(rev), '; E recomputed exactly by one program only', len(one))
