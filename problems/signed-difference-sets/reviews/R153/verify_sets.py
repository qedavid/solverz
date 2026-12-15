"""Check every objects/O*.txt from scratch as a signed difference set, and methods.tsv rows against it and instances.csv."""
import csv, glob, os, re, itertools, collections
def load(path):
    lines = open(path, encoding='utf-8').read().split('\n')
    m = re.match(r'(\S+) \((\d+),(-?\d+),(-?\d+)\)', lines[0])
    grp, v, k, lam = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4))
    mods = [int(x) for x in re.findall(r'C(\d+)', grp)]
    D = {}
    for ln in lines[1:]:
        ln = ln.strip()
        if not ln: continue
        *xs, s = ln.split()
        x = tuple(int(t) for t in xs)
        assert len(x) == len(mods) and all(0 <= a < q for a, q in zip(x, mods)), (path, ln)
        assert x not in D, (path, 'dup', x)
        D[x] = 1 if s == '+' else -1 if s == '-' else int(s)
    return grp, mods, v, k, lam, D
def check(mods, v, k, lam, D):
    prod = 1
    for q in mods: prod *= q
    if prod != v or len(D) != k or any(abs(c) != 1 for c in D.values()): return 'size/coeff'
    ac = collections.Counter()
    items = list(D.items())
    for (x, a) in items:
        for (y, b) in items:
            ac[tuple((p - q) % m for p, q, m in zip(x, y, mods))] += a * b
    zero = tuple(0 for _ in mods)
    if ac[zero] != k: return 'center'
    for g in itertools.product(*[range(q) for q in mods]):
        if g != zero and ac[g] != lam: return f'shift {g}: {ac[g]}'
    return 'ok'
res = {}
for f in sorted(glob.glob('objects/O*.txt'), key=lambda p: int(re.findall(r'\d+', os.path.basename(p))[0])):
    grp, mods, v, k, lam, D = load(f)
    res[os.path.basename(f)[:-4]] = (grp, v, k, lam, check(mods, v, k, lam, D))
bad = {o: r for o, r in res.items() if r[4] != 'ok'}
print('objects', len(res), 'bad', len(bad), list(bad.items())[:5])
inst = {r['id']: r for r in csv.DictReader(open('instances.csv', encoding='utf-8'))}
rows = list(csv.DictReader(open('papers/P2/data/existence/methods.tsv', encoding='utf-8'), delimiter='\t'))
mis = []
for r in rows:
    o = res.get(r['object'])
    if o is None: mis.append((r['id'], 'no object')); continue
    g = r['group'].replace(' ', '')
    if (o[1], o[2], o[3]) != (int(r['v']), int(r['k']), int(r['lam'])) or o[0] != g: mis.append((r['id'], o[:4], r['group']))
    key = inst[r['id']]['key']
    mods = sorted(int(x) for x in re.findall(r'C(\d+)', g))
    kk = re.match(r'SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]*)\]\)', key)
    if (int(kk.group(1)), int(kk.group(2)), int(kk.group(3))) != (o[1], o[2], o[3]) or sorted(int(x) for x in kk.group(4).split(',') if x) != [q for q in mods if q > 1]:
        mis.append((r['id'], key, g))
print('methods rows', len(rows), 'mismatches', len(mis), mis[:5])
print('method classes', collections.Counter(r['method_class'] for r in rows).most_common())
