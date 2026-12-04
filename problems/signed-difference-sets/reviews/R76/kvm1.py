"""Angle D over the table (exploration): rows with k = v - 1. For both signs of s: |E| = (v - 1 - s')/2, beta = lam - v + 2 + 4|E|.
4 | beta and v odd: parities of beta/4 and |E| - beta/4 mixed -> impossible; both odd and |E| != (v-1)/2 -> impossible.
beta = 2 mod 4: E(g) + E(-g) = 1 for all g != 0 -> needs v odd. beta odd -> impossible (coefficient mod 2 at g != 0)."""
import csv, re, math
from collections import Counter
ROOT = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets'
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')
def verdict(v, k, lam):
    s2 = k + lam * (v - 1); s = math.isqrt(s2)
    if s * s != s2: return 'nosq'
    outs = []
    for sp in {s, -s}:
        if (v - 1 - sp) % 2: outs.append('parity'); continue
        E = (v - 1 - sp) // 2; b = lam - v + 2 + 4 * E
        if b % 2: outs.append('beta-odd'); continue
        if b % 4 == 2:
            outs.append('skew' if v % 2 else 'skew-even-v'); continue
        if v % 2 == 0: outs.append('pds-even-v'); continue
        q = b // 4
        if q % 2 == 0 and (E - q) % 2 == 0: outs.append('fixed')
        elif q % 2 == 1 and (E - q) % 2 == 1: outs.append('fixed-compl' if 2 * E == v - 1 else 'D2-dead')
        else: outs.append('D2-dead')
    return '/'.join(sorted(set(outs)))
tab = Counter(); show = []
for r in csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8')):
    m = KEY.match(r['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3])
    if k != v - 1: continue
    vd = verdict(v, k, lam)
    tab[(r['status'], vd)] += 1
    if r['status'] != 'none' or (v, k, lam) in [(81, 80, 19), (243, 242, 161)]: show.append((r['id'], r['key'], r['status'], vd, r['evidence'][:50]))
for key in sorted(tab): print(key, tab[key])
for x in show: print(*x)
