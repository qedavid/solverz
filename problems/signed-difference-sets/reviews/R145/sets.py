"""Every sets/*.txt is an SDS with its key's parameters; cross-check with cases.csv."""
import os, re, sys, csv, itertools, json
sys.stdout.reconfigure(encoding="utf-8")
U = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked'
rows = list(csv.DictReader(open(U + '/cases.csv', encoding='utf-8', newline='')))
bad = []; parsed = {}
def parse(path):
    L = open(path, encoding='utf-8').read().split('\n')
    m = re.match(r'^(C\d+(?:xC\d+)*) \((\d+),(\d+),(-?\d+)\)$', L[0].strip())
    ms = [int(x) for x in m[1][1:].split('xC')]
    v, k, lam = int(m[2]), int(m[3]), int(m[4])
    D = {}
    for l in L[1:]:
        if not l.strip(): continue
        *c, s = l.split()
        c = tuple(int(x) for x in c)
        assert len(c) == len(ms) and all(0 <= a < b for a, b in zip(c, ms)), (path, l)
        assert s in '+-' and len(s) == 1, (path, l)
        assert c not in D, ('dup', path, l)
        D[c] = 1 if s == '+' else -1
    return ms, v, k, lam, D
def is_sds(ms, k, lam, D):
    if len(D) != k: return 'k'
    acc = {}
    it = list(D.items())
    for x, a in it:
        for y, b in it:
            g = tuple((yy - xx) % m for xx, yy, m in zip(x, y, ms))
            acc[g] = acc.get(g, 0) + a * b
    v = 1
    for m in ms: v *= m
    zero = tuple(0 for _ in ms)
    nz = [g for g in acc if g != zero]
    # every g != 0 must have value lam; those absent have value 0
    if any(acc[g] != lam for g in nz): return 'lam'
    if lam != 0 and len(nz) != v - 1: return 'missing differences'
    return None
files = sorted(os.listdir(U + '/sets'))
for f in files:
    ms, v, k, lam, D = parse(U + '/sets/' + f)
    key = f[:-4]
    m = re.match(r'^SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)$', key)
    if not m: bad.append((f, 'name')); continue
    if (int(m[1]), int(m[2]), int(m[3])) != (v, k, lam) or [int(x) for x in m[4].split(',')] != ms: bad.append((f, 'header vs name'))
    p = 1
    for x in ms: p *= x
    if p != v: bad.append((f, 'v'))
    e = is_sds(ms, k, lam, D)
    if e: bad.append((f, e))
    parsed[f] = (ms, k, lam, D)
print('set files', len(files), 'bad', bad)
csv_sets = [r for r in rows if r['set_file']]
print('csv rows with set_file', len(csv_sets), 'exists rows', sum(r['answer'] == 'exists' for r in rows))
listed = {r['set_file'] for r in csv_sets}
print('set files not in csv', sorted({'sets/' + f for f in files} ^ {s if s.startswith('sets/') else 'sets/' + s for s in listed})[:10])
for r in csv_sets:
    sf = r['set_file'].split('/')[-1]
    if r['answer'] != 'exists': print('set for none row', r['gordon_key'])
    if r['gordon_key'] and sf != r['gordon_key'] + '.txt': print('name mismatch', r['gordon_key'], sf)
    ms, k, lam, D = parsed[sf]
    if (k, lam) != (int(r['k']), int(r['lambda'])) or ms != [int(x[1:]) for x in r['group'].split(' x ')]: print('csv mismatch', sf)
noset = [r for r in rows if r['answer'] == 'exists' and not r['set_file']]
print('exists without set_file', len(noset), set(r['lean_theorem'].split('.')[1] for r in noset))
json.dump({f: [p[0], p[1], p[2], [[list(c), s] for c, s in p[3].items()]] for f, p in parsed.items()}, open('sets.json', 'w'))
