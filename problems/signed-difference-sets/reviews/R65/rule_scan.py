"""H93: independent re-implementation of the inertia none-rule (my derivation), run on all instances.csv rows.
Rule (G = Z_p x K, p odd prime, p || v, |K| > 1, n = p^a, a odd, every z with (p-1)z = 0 of odd order):
  a = 1                          -> none (p A A* = 1 + lam K impossible)
  p !| lam or p !| s             -> none
  |s|/p > k_A or k_A + n/p > |K| -> none     (k_A = n/p^2 + lam/p)
  k_A < 0 or ...                 -> none
Compare with F1's inertia_scan.rule on every row; list exists rows / rows with known sets that would be killed."""
import csv, re, math, sys, glob, os
from math import gcd
sys.path.insert(0, r"problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/F1-cyclic")
from sdslib import factor, WT, MAIN
def isprime(p): return p > 1 and all(p % d for d in range(2, int(p ** .5) + 1))
def my_rule(v, k, lam, fac):
    n = k - lam
    if n <= 1: return None
    f = factor(n)
    if len(f) != 1: return None
    (p, a), = f.items()
    if p == 2 or v % p or v % (p * p) == 0 or v == p: return None
    # K: remove the Z_p from the group; exponent of K = lcm of the p-free parts of the factors
    eK = 1
    for m in fac:
        mm = m // p if m % p == 0 else m
        eK = eK * mm // gcd(eK, mm)
    # largest order of an element z with (p-1) z = 0 is gcd(p-1, eK); some z has even order iff it is even
    if gcd(p - 1, eK) % 2 == 0 or a % 2 == 0: return 'open'
    s2 = n + lam * v; s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2: return 'none:s'
    if a == 1: return 'none:a1'
    if lam % p or s % p: return 'none:div'
    kA = n // p ** 2 + lam // p
    Kord = v // p
    if kA < 0 or s // p > kA or kA + n // p > Kord: return 'none:size'
    return 'descend'
if __name__ == '__main__':
    import inertia_scan as S
    rows = list(csv.DictReader(open(WT + '/problems/signed-difference-sets/instances.csv' if False else WT + '/instances.csv', newline='', encoding='utf-8')))
    print('rows', len(rows))
    known = set()
    for f in glob.glob(WT + '/objects/*.txt') + glob.glob(MAIN + '/objects/*.txt'):
        l = open(f, encoding='utf-8').readline()
        m = re.match(r'(\S+)\s+\((\d+),(\d+),(-?\d+)\)', l)
        dims = sorted(int(x) for x in m[1].lstrip('C').split('xC'))
        known.add((int(m[2]), int(m[3]), int(m[4]), tuple(dims)))
    tally = {}; disagree = []; kills = []
    for r in rows:
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
        v, k, lam = int(m[1]), int(m[2]), int(m[3]); fac = [int(x) for x in m[4].split(',')]
        mine = my_rule(v, k, lam, fac); theirs = S.rule(r['key'])
        t0 = theirs[0] if theirs else None
        mn = mine.split(':')[0] if mine else None
        tm = {'square': 'open', 'even-twist': 'open'}.get(t0, t0)
        if mn != tm: disagree.append((r['id'], r['key'], mine, theirs))
        if mine and mine.startswith('none'):
            kills.append(r['id'])
            if r['status'] == 'exists' or (v, k, lam, tuple(sorted(fac))) in known:
                print('CONTROL FAIL', r['id'], r['key'], r['status'], mine)
        key = (r['status'], mine); tally[key] = tally.get(key, 0) + 1
    for k_, c in sorted(tally.items(), key=str): print(k_, c)
    print('disagreements with F1 rule:', len(disagree))
    for d in disagree[:30]: print('  ', d)
    open_kills = [i for i in kills if next(r for r in rows if r['id'] == i)['status'] == 'open']
    print('open rows killed by my rule:', len(open_kills), open_kills)
