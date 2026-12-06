"""Recount Table tab:triples (build/existence-triples.tex): rows, groups, cyclic rows, parameter arithmetic, and
compare its (v,k,lambda,group) list with the stored sets (objects/)."""
import re, math, collections, glob
B = chr(92)
t = open('papers/P2/build/existence-triples.tex', encoding='utf-8').read()
rows2 = [ln for ln in t.split('\n') if re.match(r'^\d+ & ', ln)]
ZP = re.compile('mathbb[{]Z[}]_[{]?(\d+)[}]?(?:[\^][{]?(\d+)[}]?)?')
nsets = 0; ncyc = 0; bad = []; allg = []; dag = 0; star = 0
for ln in rows2:
    parts = [p.strip() for p in ln.rstrip(B).split('&')]
    v, k, lam_s, n, cell = int(parts[0]), int(parts[1]), parts[2], int(parts[3]), parts[4]
    lam = int(re.match(r'-?\d+', lam_s).group(0)); star += 'ast' in lam_s
    gs = []
    for g in cell.split(', '):
        dag += 'dagger' in g
        mods = []
        for q, e in ZP.findall(g):
            mods += [int(q)] * (int(e) if e else 1)
        gs.append(tuple(sorted(mods)))
    nsets += len(gs); ncyc += any(len(g) == 1 for g in gs)
    s2 = n + lam * v
    if n != k - lam or math.isqrt(s2) ** 2 != s2: bad.append((v, k, lam, n, 'arith'))
    for g in gs:
        if math.prod(g) != v: bad.append((v, k, lam, g, 'order'))
        allg.append((v, k, lam, g))
print('triples', len(rows2), 'sets', nsets, 'cyclic rows', ncyc, 'starred', star, 'daggered groups', dag, 'bad', bad[:5])
objs = collections.Counter()
for f in glob.glob('objects/O*.txt'):
    h = open(f, encoding='utf-8').readline()
    m = re.match(r'(\S+) \((\d+),(-?\d+),(-?\d+)\)', h)
    objs[(int(m.group(2)), int(m.group(3)), int(m.group(4)), tuple(sorted(int(x) for x in re.findall(r'C(\d+)', m.group(1)) if int(x) > 1)))] += 1
missing = [g for g in allg if g not in objs]
print('table entries without a stored object of the same parameters and group:', len(missing), missing[:6])
print('duplicate entries', [g for g, c in collections.Counter(allg).items() if c > 1][:5])
