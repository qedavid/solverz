# Controls from the main folder's merged set list: every set whose row has Sylow-3 = Z3 x Z3 (any self-conjugacy);
# writes each to a temporary object file and runs ctl.check on it.
import re, sys, os, itertools, json
sys.argv = [sys.argv[0]]
import ctl
fn = 'F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/merge/sets_all.tsv'
os.makedirs('tsvsets', exist_ok=True)
for line in open(fn, encoding='utf-8'):
    p = line.rstrip('\n').split('\t')
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)', p[1]) if len(p) > 5 else None
    if not m: continue
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); grp = [int(x) for x in m[4].split(',')]
    if [ctl.nu(3, g) for g in grp].count(1) != 2 or any(ctl.nu(3, g) >= 2 for g in grp): continue
    s = p[5]
    if len(s) != v: print(p[0], 'bad length'); continue
    path = 'tsvsets/%s.txt' % p[0]
    with open(path, 'w') as f:
        f.write('C' + 'xC'.join(map(str, grp)) + ' (%d,%d,%d)\n' % (v, k, lam))
        for x, c in zip(itertools.product(*[range(g) for g in grp]), s):
            if c != '0': f.write(' '.join(map(str, x)) + ' ' + c + '\n')
    print(p[0], ctl.check(path)); sys.stdout.flush()
