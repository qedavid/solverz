"""C56 (inertia rule): re-derive applicability per row and controls, independent of solver/inertiarows.py."""
import sys, re, itertools
sys.path.insert(0, '.')
from common import *
import numpy as np
R = rows()
def applies(v, k, l):
    """Rule: n = k - lam odd prime p, p | v, some odd prime e != p with e | v (then G maps onto Z_pe)."""
    p = k - l
    if p < 3 or not isprime(p) or v % p: return []
    return [e for e in factor(v) if e != p and e != 2]
def t_ok(p, e, t, w):
    M = p * e
    return (t % e == 1 and pow(t, p - 1, M) == 1 and (t - 1) * w % p == 1
            and order(t % p, p) == p - 1)
# 1. the 44 rows
mine = ids('C56'); bad = []
for i in mine:
    r = R[i]; v, k, l, ms = parse(r['key']); es = applies(v, k, l)
    mod = r['lean'].split('.')[2] if r['lean'].count('.') > 2 else None
    src = ''.join(open(f'{ROOT}/lean/SignedDifferenceSets/InertiaRows/{p}.lean', encoding='utf-8').read() for p in ['Part01', 'Part02'])
    thm = r['lean'].split('.')[-1]
    m = re.search(r'theorem %s : ¬ HasSDS \((.*?)\) (\d+) \(?(-?\d+)\)?\s*:=\s*not_hasSDS_of_inertiaRow \(ms := \[([\d, ]*)\]\) \(A := \[([\d, ]*)\]\) \(P := \[([\d, ]*)\]\) \(M := (\d+)\)\s*\(c := (\d+)\) \(p := (\d+)\) \(e := (\d+)\) \(t := (\d+)\) \(w := (\d+)\)' % thm, src)
    if not m: bad.append((i, 'theorem not parsed')); continue
    G, kk, ll, mss, A, P, M, c, p, e, t, w = m.groups()
    kk, ll, M, c, p, e, t, w = map(int, (kk, ll, M, c, p, e, t, w)); mss = [int(x) for x in mss.split(',')]
    exp_G = ' × '.join(f'ZMod {x}' for x in ms)
    ok = (G == exp_G and kk == k and ll == l and mss == ms and M == p * e and c * M == v and p == k - l
          and e in es and t_ok(p, e, t, w))
    # the map x -> sum A_i x_i mod M is onto ZMod M: some coefficient A_i * (ms_i-generator) generates
    A = [int(x) for x in A.split(',')]; Pv = [int(x) for x in P.split(',')]
    ok = ok and all((M * A[j]) % 1 == 0 for j in range(len(ms)))
    ok = ok and all((A[j] * ms[j]) % M == 0 for j in range(len(ms)))  # well defined
    ok = ok and sum(a * x for a, x in zip(A, Pv)) % M == 1 % M        # preimage of 1
    if not ok: bad.append((i, m.groups()))
print('C56 rows', len(mine), 'bad', bad)
# 2. controls: rule applicability over the whole table
cnt = {}
for i, r in R.items():
    v, k, l, ms = parse(r['key'])
    if applies(v, k, l):
        cnt.setdefault(r['status'], []).append(i)
print({s: len(x) for s, x in cnt.items()})
print('exists rows the rule would kill:', cnt.get('exists', []))
print('open rows the rule would kill:', cnt.get('open', [])[:20])
none_ids = set(cnt.get('none', [])); print('C56 rows all in applicable set:', set(mine) <= none_ids)
