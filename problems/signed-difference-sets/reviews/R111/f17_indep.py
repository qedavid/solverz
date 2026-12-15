"""Independent re-derivation of the transfer predictions for families with v <= 64 (own subgroup enumeration,
own CrossConst test, iso types by d-torsion counts). Compares with scratch/transfer predictions."""
import os, re, csv, json, itertools, collections, sys
VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 64
def load(path):
    f = open(path); head = f.readline().split()
    ms = tuple(int(t[1:]) for t in head[0].split('x')); vkl = tuple(map(int, head[1].strip('()').split(',')))
    D = {}
    for line in f:
        t = line.split()
        if t: D[tuple(map(int, t[:-1]))] = 1 if t[-1] == '+' else -1
    return ms, vkl, D
def elems(ms): return list(itertools.product(*[range(m) for m in ms]))
def add(ms, a, b): return tuple((x + y) % m for m, x, y in zip(ms, a, b))
def neg(ms, a): return tuple((-x) % m for x, m in zip(ms, a))
def subgroups(ms):
    E = elems(ms); z = tuple(0 for _ in ms); seen = {frozenset([z])}; todo = [frozenset([z])]
    while todo:
        S = todo.pop(); 
        for g in E:
            if g in S: continue
            T = set(S); frontier = list(S)
            while frontier:
                x = frontier.pop(); y = add(ms, x, g)
                if y not in T:
                    T.add(y); frontier.append(y)
                    for s in list(T): 
                        w = add(ms, s, y)
                        if w not in T: T.add(w); frontier.append(w)
            T = frozenset(T)
            if T not in seen: seen.add(T); todo.append(T)
    return seen
def mul(ms, d, x): return tuple((d * a) % m for a, m in zip(x, ms))
def divs(n): return [d for d in range(1, n + 1) if n % d == 0]
def typ_sub(ms, S):
    n = len(S); z = tuple(0 for _ in ms)
    return tuple(sum(1 for x in S if mul(ms, d, x) == z) for d in divs(n))
def typ_quot(ms, S, E):
    q = len(E) // len(S); reps = {}
    for x in E:
        c = min(add(ms, x, s) for s in S); reps[c] = 1
    return tuple(sum(1 for c in reps if mul(ms, d, c) in S) for d in divs(q))
def cross_const(ms, S, D):
    E = elems(ms); cos = {}
    for x in E: cos.setdefault(min(add(ms, x, s) for s in S), x)
    Sl = list(S); reps = list(cos)
    Dv = lambda x: D.get(x, 0)
    for x in reps:
        for y in reps:
            if x == y: continue
            vals = {sum(Dv(add(ms, x, a)) * Dv(add(ms, add(ms, y, a), m)) for a in Sl) for m in Sl}
            if len(vals) > 1: return None
    sig = [sum(Dv(add(ms, r, a)) for a in Sl) for r in reps]
    c = collections.Counter(sig)
    flat = len(c) == 1 or (len(c) == 2 and min(c.values()) == 1)
    return flat
OBJ = 'objects'
objs = []
for fn in os.listdir(OBJ):
    if fn.startswith('O') and fn.endswith('.txt'):
        ms, vkl, D = load(os.path.join(OBJ, fn))
        if vkl[0] <= VMAX: objs.append((fn[:-4], ms, vkl, D))
rows = list(csv.DictReader(open('instances.csv', encoding='utf-8')))
def rowgrp(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return (int(m.group(1)), int(m.group(2)), int(m.group(3))), tuple(int(t) for t in m.group(4).split(','))
fam = collections.defaultdict(list)
for r in rows:
    vkl, ms = rowgrp(r['key'])
    if vkl[0] <= VMAX: fam[vkl].append((r['id'], ms, r['status']))
subcache = {}
def subinfo(ms):
    if ms not in subcache:
        E = elems(ms); subcache[ms] = [(S, typ_sub(ms, S), typ_quot(ms, S, E)) for S in subgroups(ms) if 1 < len(S) < len(E)]
    return subcache[ms]
reach = collections.defaultdict(set)
for name, ms, vkl, D in objs:
    hits = [(len(S), t, q, f) for S, t, q in subinfo(ms) for f in [cross_const(ms, S, D)] if f is not None]
    for rid, hms, st in fam.get(vkl, []):
        info = {(len(S), t, q) for S, t, q in subinfo(hms)}; tN = {(len(S), t) for S, t, q in subinfo(hms)}
        for n, t, q, f in hits:
            if (n, t, q) in info or (f and (n, t) in tN): reach[rid].add(name)
old = collections.defaultdict(set)
for fn in ['pred_scan_460.json', 'pred_scan2_16.json', 'pred_scan_only_500.json']:
    for r, hs in json.load(open('scratch/transfer/' + fn)).items():
        for h in hs: old[r].add(h[0])
st = {r['id']: r['status'] for r in rows}
mine = set(reach); theirs = {r for r in old if rowgrp([x for x in rows if x['id'] == r][0]['key'])[0][0] <= VMAX}
print('objects', len(objs), 'rows reached (mine)', len(mine), collections.Counter(st[r] for r in mine))
print('theirs (v <=', VMAX, ')', len(theirs), '; only mine', sorted(mine - theirs)[:20], '; only theirs', sorted(theirs - mine)[:20])
