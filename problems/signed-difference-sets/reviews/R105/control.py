"""Positive control: the mirror must kill every row theorem's row; coverage counts on exists rows."""
import csv, re, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from crit import row_test, ROOT
import glob
rows = {r['id']: r for r in csv.DictReader(open(os.path.join(ROOT, 'instances.csv'), encoding='utf-8'))}
L = os.path.join(ROOT, 'lean', 'SignedDifferenceSets')
need = {'IndexQRows': 'c104', 'IndexQSignRows': 'c105', 'OneZeroRows': 'c107'}
miss = []
for folder, crit in need.items():
    tot = 0
    for f in glob.glob(os.path.join(L, folder, '*.lean')):
        if folder == 'IndexQRows' and f.endswith('Part02.lean'): continue
        for name in re.findall(r'theorem\s+(n\d+)_not_hasSDS', open(f, encoding='utf-8').read()):
            r = rows['N' + name[1:]]
            m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
            res = row_test([int(x) for x in m[4].split(',')], int(m[2]), int(m[3]), maxv=10**6)
            tot += 1
            if not res.get(crit): miss.append((folder, r['id'], r['key'], res))
    print(folder, tot)
print('not killed by mirror:', miss)
cov = {'c104': 0, 'c107k': 0, 'c105': 0}
for r in rows.values():
    if r['status'] != 'exists': continue
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
    res = row_test([int(x) for x in m[4].split(',')], int(m[2]), int(m[3]), maxv=10**6)
    if 'c104' in res: cov['c104'] += 1
    if 'c105' in res: cov['c105'] += 1
    if int(m[2]) == int(m[1]) - 1 and (int(m[2]) - int(m[3])) % 4 == 1: cov['c107k'] += 1
print('exists rows where criterion applies', cov)
