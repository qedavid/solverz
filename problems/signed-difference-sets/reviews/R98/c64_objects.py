"""C64 control on stored sets: fibre types over V = G / (q-torsion) satisfy the derived conditions."""
import sys; sys.path.insert(0, '.')
from common import *
import itertools
from c64_check import shape, type_ok, excluded, kof
from collections import defaultdict
n = 0; bad = []
for o, ms, v, k, l, D in load_objects():
    s = shape(v, k, l, ms)
    if not s: continue
    q, c = s; n += 1
    mod = [m // q if m % q == 0 else m for m in ms]
    S = defaultdict(int); K = defaultdict(int)
    for x in itertools.product(*[range(m) for m in ms]):
        d = int(D[x])
        if d:
            key = tuple(a % b for a, b in zip(x, mod)); S[key] += d; K[key] += 1
    fib = list(itertools.product(*[range(m) for m in mod]))
    msg = []
    if any(S[f] % q for f in fib): msg.append('sum not divisible by q')
    Dl = {f: S[f] // q for f in fib}
    rs = {}
    for f in fib:
        num = K[f] - Dl[f] ** 2
        if num < 0 or num % (q - 1): msg.append('r not integer'); break
        rs[f] = num // (q - 1)
    if not msg:
        if sum(rs.values()) != q + 1: msg.append('sum r != q+1')
        vals = sorted(set(Dl.values()))
        cnt = {x: list(Dl.values()).count(x) for x in vals}
        rigid = len(vals) == 1 or (len(vals) == 2 and abs(vals[0] - vals[1]) == 1 and min(cnt.values()) == 1)
        if not rigid: msg.append('not rigid %s' % cnt)
        for f in fib:
            if not any(type_ok(q, Dl[f], a, rs[f] - a) for a in range(rs[f] + 1)): msg.append('TypeOk fails'); break
    if excluded(q, c, k): msg.append('excluded!')
    print(o, ms, (v, k, l), 'q', q, 'fibres (Delta, r):', sorted((Dl.get(f), rs.get(f)) for f in fib)[:6], msg or 'OK')
    if msg: bad.append(o)
print(n, 'stored sets of S8 shape; failing:', bad)
