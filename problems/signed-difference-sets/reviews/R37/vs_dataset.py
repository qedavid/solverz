"""C29 scan vs Gordon's dataset cwm.json (n <= 1000, s < 20): verify every listed matrix, run C29's step checks on it,
and tabulate C29 kills by the dataset's status. Usage: python -I vs_dataset.py <cwm.json>"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from load_cwm import load
from scan_cw import c29, known
from objects_cw import is_cw, check

d = load(sys.argv[1])
# 1. every listed matrix: a CW of weight s^2, C29 does not kill it, its congruences hold
nsets = bad = fails = kills = 0; quot = qt = 0
for (n, s), v in sorted(d.items()):
    for P, N in v.get('sets', []):
        w = [0] * n
        for x in P: w[x % n] += 1
        for x in N: w[x % n] -= 1
        nsets += 1
        if not (is_cw(w) and sum(a * a for a in w) == s * s): bad += 1; print('not a CW:', n, s); continue
        if n <= 400:
            a, b, f, k = check(w); quot += a; qt += b; fails += f; kills += bool(k)
print(f'listed matrices {nsets}, not CW {bad}; step checks (n<=400): quotients {quot}, q-tests {qt}, fails {fails}, killed {kills}')
# 2. C29 kills by status
by = collections.Counter(); openhits = []; clash = []
for (n, s), v in d.items():
    if s < 2: continue
    h = c29(n, s)
    if not h: continue
    by[v['status']] += 1
    if v['status'] in ('Yes', 'All', 'RDS Construction') or known(n, s): clash.append((n, s, v['status'], h[0]))
    if v['status'] == 'Open': openhits.append((n, s * s, h[0]))
print('C29 kills by dataset status:', dict(by), ' clashes:', clash[:10])
print('Open entries killed:', len(openhits))
for x in sorted(openhits): print('  CW(%d,%d)' % x[:2], 'm,p,b,Q,c =', x[2], ' n<=200,k<=100' if x[0] <= 200 and x[1] <= 100 else '')
