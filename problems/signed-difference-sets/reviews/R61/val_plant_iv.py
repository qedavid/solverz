# Planted control: for known sets projected to coordinate quotients, some translate of the image must survive the
# search restricted to its own character values (lists complete, symmetry breaking keeps it, checks pass).
import os, re, math, sys, glob, itertools
import qimg
from qimg import search
qimg.FPCAP = 300000000
from val_objects_lib import load, direct_ok
OBJ = r'problems/signed-difference-sets/objects'
maxq = int(sys.argv[1]); vmax = int(sys.argv[2]); omax = int(sys.argv[3])
tot = ok = bad = skip = 0
for f in sorted(glob.glob(os.path.join(OBJ, 'O*.txt')), key=lambda f: int(re.sub(r'\D', '', os.path.basename(f)))):
    if int(re.sub(r'\D', '', os.path.basename(f))) > omax: break
    mods, v, k, l, D = load(f)
    if v > vmax: continue
    n = k - l; ts = sum(D.values())
    if ts < 0: D = {x: -y for x, y in D.items()}
    s = abs(ts)
    divs = [[d for d in range(1, m + 1) if m % d == 0] for m in mods]
    qs = sorted([list(c) for c in itertools.product(*divs) if 2 <= math.prod(c) <= maxq], key=lambda c: -math.prod(c))[:4]
    for qm in qs:
        q = math.prod(qm); w = v // q
        el = list(itertools.product(*[range(m) for m in qm])); ix = {e: i for i, e in enumerate(el)}
        Y = [0] * q
        for x, y in D.items(): Y[ix[tuple(a % m for a, m in zip(x, qm))]] += y
        P = dict(w=w, n=n, mu=l * w, s=s, ptot=(k + s) // 2)
        if not direct_ok(Y, qm, **P): print('DIRECT FAIL', os.path.basename(f), qm); bad += 1; continue
        res = []
        try:
            for g in el:
                Yt = [Y[ix[tuple((a + b) % m for a, b, m in zip(e, g, qm))]] for e in el]
                r = search(qm, tlimit=60, log=lambda *a: None, plant=Yt, iv=4, **P)
                res.append(r['result'])
                if r['result'] in ('IMAGE', 'LIST-MISS'): break
        except ValueError as e: skip += 1; continue
        tot += 1
        if res[-1] == 'IMAGE': ok += 1
        else: bad += 1; print('PLANT FAIL', os.path.basename(f), mods, (v, k, l), qm, res[-1], len(res), flush=True)
    print('done', os.path.basename(f), 'tot', tot, 'ok', ok, 'bad', bad, 'skip', skip, flush=True)
print('cases', tot, 'ok', ok, 'bad', bad, 'skip', skip)
