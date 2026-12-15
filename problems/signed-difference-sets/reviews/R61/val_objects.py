# Control: project every known set (objects/) onto coordinate quotients; the image must satisfy the image conditions
# (checked directly) and qimg.search(count_all) must list its translation class. Cap per case.
import os, re, math, sys, glob, itertools, time
from qimg import search
OBJ = r'problems/signed-difference-sets/objects'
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
maxq = int(sys.argv[1]) if len(sys.argv) > 1 else 36; cap = float(sys.argv[2]) if len(sys.argv) > 2 else 20; NQ = int(sys.argv[3]) if len(sys.argv) > 3 else 1
ONLY = set(sys.argv[4].split(',')) if len(sys.argv) > 4 else None
tot = found = miss = dbad = tout = 0
for f in sorted(glob.glob(os.path.join(OBJ, 'O*.txt')), key=lambda f: int(re.sub(r'\D', '', os.path.basename(f)))):
    if ONLY and os.path.basename(f)[:-4] not in ONLY: continue
    mods, v, k, l, D = load(f)
    if v > 450: continue
    n = k - l; s2 = n + l * v; s = math.isqrt(s2)
    tot_s = sum(D.values())
    if tot_s < 0: D = {x: -y for x, y in D.items()}
    s = abs(tot_s); assert s * s == s2
    divs = [[d for d in range(1, m + 1) if m % d == 0] for m in mods]
    qs = [list(c) for c in itertools.product(*divs) if 4 <= math.prod(c) <= maxq and math.prod(c) < v]
    qs = sorted(qs, key=lambda c: -math.prod(c))[:NQ]
    for qm in qs:
        q = math.prod(qm); w = v // q
        el = list(itertools.product(*[range(m) for m in qm])); ix = {e: i for i, e in enumerate(el)}
        Y = [0] * q
        for x, y in D.items(): Y[ix[tuple(a % m for a, m in zip(x, qm))]] += y
        P = dict(w=w, n=n, mu=l * w, s=s, ptot=(k + s) // 2)
        tot += 1
        if not direct_ok(Y, qm, **P): dbad += 1; print('DIRECT FAIL', f, qm); continue
        try: r = search(qm, tlimit=cap, count_all=True, log=lambda *a: None, **P)
        except ValueError as e: print('skip', os.path.basename(f), qm, e, flush=True); tot -= 1; continue
        if r['result'] == 'TIMEOUT' or not r['complete']:
            tout += 1
            print('timeout', os.path.basename(f), qm, 'sols so far', r['sols'], flush=True)
            continue
        trans = {tuple(Y[ix[tuple((a + b) % m for a, b, m in zip(e, g, qm))]] for e in el) for g in el}
        if trans & set(r['all']): found += 1; print('ok', os.path.basename(f), qm, 'images', r['sols'], flush=True)
        else: miss += 1; print('MISSED', os.path.basename(f), mods, (v, k, l), qm, r['result'], r['sols'])
print('cases', tot, 'found', found, 'missed', miss, 'direct-fail', dbad, 'timeout', tout)
