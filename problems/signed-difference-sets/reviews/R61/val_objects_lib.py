import re, itertools
def load(f):
    L = open(f, encoding='utf-8').read().split('\n')
    m = re.match(r'(\S+) \((\d+),(\d+),(-?\d+)\)', L[0]); mods = [int(t) for t in m[1].replace('C', '').split('x')]
    v, k, l = int(m[2]), int(m[3]), int(m[4]); D = {}
    for x in L[1:]:
        t = x.split()
        if t: D[tuple(int(u) for u in t[:-1])] = 1 if t[-1] == '+' else -1
    return mods, v, k, l, D
def direct_ok(Y, qm, w, n, mu, s, ptot):
    el = list(itertools.product(*[range(m) for m in qm])); ix = {e: i for i, e in enumerate(el)}
    if sum(Y) != s or any(abs(y) > w for y in Y): return False
    for g in el:
        c = sum(Y[ix[e]] * Y[ix[tuple((a + b) % m for a, b, m in zip(e, g, qm))]] for e in el)
        if c != (n + mu if not any(g) else mu): return False
    return sum(max(0, y) for y in Y) <= ptot <= sum((w + y) // 2 for y in Y)
