# Run qimg on each H90 quotient-kill row's killing quotient (from rows_src.txt). Value lists: exact FP when phi(d) <= PHIMAX,
# else the root-of-unity list when n is square and every prime of n is self-conjugate mod d, else skip.
import sys, re, math, time, os, subprocess
EXE = r'problems/signed-difference-sets/scratch/parallel/round2/H90/fpl/target/release/fpl.exe'
os.makedirs('lists', exist_ok=True)
def fpl(d, n):  # own Rust Fincke-Pohst (fpl/), exact leaf check; cached in lists/
    f = 'lists/%d_%d.txt' % (d, n)
    if not os.path.exists(f):
        out = subprocess.run([EXE, str(d), str(n), '200000000000'], capture_output=True, text=True).stdout
        open(f, 'w').write(out)
    L = open(f).read().splitlines()
    if not L[0].endswith('COMPLETE'): return None
    return [tuple(int(t) for t in l.split()) for l in L[1:]]
from qimg import params, search, fp_list, lemma_list, selfconj, factor, phi, Group, subgroups
PHIMAX = 8
out = sys.argv[1]; T = float(sys.argv[2]); only = set(sys.argv[3].split(',')) if len(sys.argv) > 3 and sys.argv[3] != 'all' else None
done = set(l.split('\t')[0] for l in open(out)) if os.path.exists(out) else set()
rows = []
for l in open('rows_src.txt'):
    t = l.split()
    q = [re.search(r'Q\[([\d,]+)\]', x) for x in t[2:]]; q = [m for m in q if m]
    if q: rows.append((t[0], [int(u) for u in q[0].group(1).split(',')]))
EXTRA = {'N2447': [2, 18], 'N6058': [2, 2, 10], 'N6059': [2, 2, 10], 'N16153': [50], 'N18749': [2, 2, 6]}  # from O3 runs/kills_*.tsv
have = {r[0] for r in rows}
rows += [(i, q) for i, q in EXTRA.items() if i not in have]
rows.sort(key=lambda r: math.prod(r[1]))
for i, quot in rows:
    if i in done or (only and i not in only): continue
    key, P = params(i, quot)
    n = P['n']; rn = math.isqrt(n)
    ds = sorted(set(math.lcm(*[m // math.gcd(x, m) for x, m in zip(e, quot)]) for e in Group(quot).el) - {1})
    lists = {}; how = []
    for d in ds:
        sc = rn * rn == n and all(selfconj(p, d) for p in factor(n))
        if phi(d) <= PHIMAX and fpl(d, n) is not None: lists[d] = fpl(d, n); how.append('%d:fp%d' % (d, len(lists[d])))
        elif sc: lists[d] = lemma_list(d, n); how.append('%d:rou%d' % (d, len(lists[d])))
        else: how.append('%d:UNLISTED' % d)
    if any('UNLISTED' in h for h in how):
        res = dict(result='SKIP', nodes=0, time=0, complete=False)
    else:
        res = search(quot, tlimit=T, lists=lists, log=lambda *a: None, **P)
    line = '\t'.join([i, key, '[%s]' % ','.join(map(str, quot)), res['result'], 'nodes=%d time=%.1f' % (res['nodes'], res['time']), ' '.join(how), ','.join(map(str, res.get('first') or []))])
    with open(out, 'a') as f: f.write(line + '\n')
    print(line[:200], flush=True)
