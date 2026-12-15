"""H98: run O4's orbsearch.exe (read-only use) on my own rational-class orbit files: reproduce rows, positive control
N15234, broken inputs (wrong mu, non-partition). Inputs written to ./o4in/."""
import os, subprocess, math, sys
import pdscore as P
EXE = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..', 'ideator', '2026-11-17-deeper', 'O4-refuter', 'eng', 'target', 'release', 'orbsearch.exe'))
os.makedirs('o4in', exist_ok=True)
def idx(x, shape):
    i = 0
    for a, m in zip(x, shape): i = i * m + a
    return i
def run(tag, shape, m, z, mu, orbs, fz=0, mode='first', cap=600):
    p = os.path.join('o4in', tag + '.txt')
    with open(p, 'w') as f:
        f.write(','.join(map(str, shape)) + '\n%d %d %d\n%s %s\n%d\n' % (m, z, mu, mode, cap, fz))
        for o in orbs: f.write(' '.join(map(str, o)) + '\n')
    r = subprocess.run([EXE, p], capture_output=True, text=True)
    out = [l for l in r.stdout.splitlines() if l.startswith('RESULT')]
    st = [l[4:] for l in r.stdout.splitlines() if l.startswith('SET ')]
    ok = None
    if st:
        E = P.elements(shape); D = {x: {'+': 1, '-': -1, '0': 0}[c] for x, c in zip(E, st[0])}
        k = sum(1 for x in E if D[x]); lam = sum(D[x] * D[P.add(x, E[1], shape)] for x in E)
        ok = P.sds_check(D, shape, k, lam), k, lam
    print(tag, out[0] if out else ('NO RESULT rc=%d %s' % (r.returncode, r.stderr.strip()[-120:])), 'direct:', ok)
if __name__ == '__main__':
    for tag, shape in (('N15234', [3, 3, 3, 3, 3]), ('N15235', [3, 3, 3, 9]), ('N15237', [3, 9, 9]), ('N15236', [3, 3, 27]), ('N15239', [9, 27])):
        orbs = [sorted(idx(x, shape) for x in c) for c in P.rational_classes(shape)]
        orbs.sort(key=lambda o: (-len(o), o[0]))
        run(tag, shape, 22, 1, 8, orbs)
    shape = [3, 3, 3, 3, 3]; orbs = [sorted(idx(x, shape) for x in c) for c in P.rational_classes(shape)]
    run('N15234_badmu12', shape, 22, 1, 12, orbs)
    run('N15234_badm23', shape, 23, 1, 8, orbs)
    run('N15234_nonpartition', shape, 22, 1, 8, orbs[:-1])
