"""Independent key check for the cases census 'johnson' (and 'published') of papers/P2/data/cases.tsv:
find `namespace X` ... `theorem hasSDS : HasSDS (ZMod a × ...) k lam` ... `end X` in lean/ and compare with the key."""
import csv, glob, re, sys
ROOT = '../../../'
rows = [r for r in csv.DictReader(open(ROOT + 'papers/P2/data/cases.tsv', encoding='utf-8'), delimiter='\t')
        if r['census'] in sys.argv[1:]]
want = {r['lean']: r for r in rows}
found = {}
for f in glob.glob(ROOT + 'lean/SignedDifferenceSets/**/*.lean', recursive=True):
    t = open(f, encoding='utf-8').read()
    if 'hasSDS' not in t and 'HasSDS' not in t: continue
    for m in re.finditer(r'^end (SignedDifferenceSets\.[\w.]+)$', t, re.M):
        ns = m.group(1)
        if ns + '.hasSDS' not in want: continue
        start = t.rfind('namespace ' + ns.split('SignedDifferenceSets.', 1)[1], 0, m.start())
        if start < 0: start = t.rfind('namespace ' + ns, 0, m.start())
        body = t[start:m.start()]
        s = re.search(r'theorem hasSDS\s*:\s*HasSDS\s*\(([^)]*)\)\s*(\d+)\s+(\d+)', body)
        if s: found[ns + '.hasSDS'] = (s.group(1), int(s.group(2)), int(s.group(3)), f.split('lean')[-1])
bad = 0
for name, r in want.items():
    k = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
    v, kk, lam, fac = int(k.group(1)), int(k.group(2)), int(k.group(3)), [int(x) for x in k.group(4).split(',')]
    if name not in found:
        print('NOT FOUND', r['id'], name); bad += 1; continue
    g, k2, l2, f = found[name]
    gf = [int(x) for x in re.findall(r'ZMod (\d+)', g)]
    ok = gf == fac and k2 == kk and l2 == lam
    if not ok: print('MISMATCH', r['id'], r['key'], g, k2, l2, f); bad += 1
print(len(want), 'cases', len(found), 'statements found', bad, 'problems')
