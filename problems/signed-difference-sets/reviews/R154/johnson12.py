"""Johnson v1.2's 89 new 'no set' verdicts (CHANGES-since-v1.1.md, read as data) against P2's census (cases.tsv)."""
import zipfile, sys, re, csv, collections as C
z = zipfile.ZipFile(sys.argv[1])
txt = z.read('sds-2026-11-v1.2/CHANGES-since-v1.1.md').decode('utf-8', 'replace')
keys = re.findall(r'`(SDS\([^`]*\))`', txt)
print('keys listed', len(keys))
rows = {r['key']: r for r in csv.DictReader(open(sys.argv[2], encoding='utf-8'), delimiter='\t')}
cnt = C.Counter()
for k in keys:
    r = rows.get(k)
    if r is None: cnt['not in table'] += 1; continue
    cnt[(r['census'], 'no-claims' if not r['claims'] else 'claims:' + ','.join(sorted({c.split(':')[0] for c in r['claims'].split(';') if c})))] += 1
for k, v in cnt.most_common(): print(k, v)
import math
ns = [rows[k] for k in keys if k in rows and rows[k]['census'] == 'not-settled']
for r in ns:
    v, k_, l = map(int, re.match(r'SDS\((\d+),(-?\d+),(-?\d+),', r['key']).groups())
    s2 = k_ - l + l * v; s = math.isqrt(s2)
    print(r['id'], r['key'], 'one-minus' if s * s == s2 and s == k_ - 2 else '')
