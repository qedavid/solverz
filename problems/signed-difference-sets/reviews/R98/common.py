"""Shared helpers for the unreviewed-rows review (independent of the project's solver)."""
import csv, re, math, os
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
def rows():
    return {r['id']: r for r in csv.DictReader(open(os.path.join(ROOT, 'instances.csv'), encoding='utf-8'))}
def parse(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)', key)
    v, k, l = map(int, m.groups()[:3]); ms = [int(x) for x in m.group(4).split(',') if x]
    return v, k, l, ms
def factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def isprime(n): return n > 1 and factor(n) == {n: 1}
def order(a, m):
    if m == 1: return 1
    x, o = a % m, 1
    while x != 1:
        x = x * a % m; o += 1
        if o > m: return None
    return o
def ids(name):
    return [l.strip() for l in open(os.path.join(ROOT, 'scratch', 'solutions-draft', f'rows-{name}.tsv')) if l.strip()]
import glob
import numpy as np
def load_objects():
    """Yield (id, ms, v, k, lam, D) with D an int array of shape ms (values -1, 0, 1)."""
    for fn in sorted(glob.glob(os.path.join(ROOT, 'objects', 'O*.txt'))):
        lines = open(fn, encoding='utf-8').read().split('\n')
        m = re.match(r'(\S+) \((\d+),(\d+),(-?\d+)\)', lines[0])
        if not m: continue
        ms = [int(x) for x in m.group(1).replace('C', '').split('x')]
        v, k, l = int(m.group(2)), int(m.group(3)), int(m.group(4))
        D = np.zeros(ms, np.int64)
        for ln in lines[1:]:
            p = ln.split()
            if not p: continue
            D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == '+' else -1
        yield os.path.basename(fn)[:-4], ms, v, k, l, D
def is_sds(D, k, l):
    F = np.fft.fftn(D.astype(float)); A = np.real(np.fft.ifftn(F * np.conj(F)))
    A = np.rint(A).astype(np.int64); z = tuple([0] * D.ndim)
    ok = A[z] == k and int((D != 0).sum()) == k
    A[z] = l
    return bool(ok and (A == l).all())
