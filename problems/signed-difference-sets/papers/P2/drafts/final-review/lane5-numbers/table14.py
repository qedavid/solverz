"""Lane 5: recompute Table 14 (parameter sets of the 457 sets, groups, cyclic count) and compare with the PDF text."""
import csv, re, sys, collections
root = sys.argv[1]; txt = sys.argv[2]
r = list(csv.DictReader(open(root + '/papers/P2/data/cases.tsv', encoding='utf-8'), delimiter='\t'))
ex = [x for x in r if x['census'] == 'ours' and x['status'] == 'exists']
P = collections.defaultdict(list)
for x in ex:
    m = re.match(r'SDS\((\d+),(-?\d+),(-?\d+),\[(.*)\]\)', x['key'])
    P[tuple(map(int, m.groups()[:3]))].append(m.group(4))
print('param sets', len(P), 'with a cyclic group', sum(any(',' not in g for g in gs) for gs in P.values()))
pages = open(txt, encoding='utf-8').read().split('\f')
seen = []
for pg in pages[104:108]:
    for line in pg.splitlines():
        m = re.match(r'^\s*(\d{2,3})\s+(\d{1,3})\s+(\d{1,3})\s*(∗)?\s+(\d{2,3})\s', line)
        if m:
            seen.append((int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(5))))
print('rows parsed', len(seen))
for t in seen:
    if t[:3] not in P or t[1] - t[2] != t[3]:
        print('NOT IN DATA or n wrong', t)
missing = sorted(set(P) - {t[:3] for t in seen})
print('in data, not parsed (check by eye):', missing)
for k in missing:
    print(k, sorted(P[k]))
for k in [(48, 24, 8), (64, 22, 6), (125, 28, 3), (243, 82, 1), (256, 106, 42), (128, 68, 4), (243, 121, 40), (343, 54, 5)]:
    print(k, len(P[k]), sorted(P[k]))
