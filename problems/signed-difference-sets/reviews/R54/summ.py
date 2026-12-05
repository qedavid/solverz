# summ.py: the numbers of report.md from checked.tsv (and universe.json).
import json, collections, re
TAB, NL = chr(9), chr(10)
rows = [l.rstrip(NL).split(TAB) for l in open('checked.tsv', encoding='utf-8') if l.strip()]
rows = [r for r in rows if r[0] != 'kind']
U = {'(%d,%d)' % (o['M'], o['n']): o for o in json.load(open('universe.json'))}
kinds = collections.Counter((r[0], r[5].split(' ')[0] if r[5] else '') for r in rows)
print('== lines by kind and verdict')
for k, v in sorted(kinds.items()): print('  ', k, v)
print('== any DIFFERENT / SHORTER:', sum(1 for r in rows if 'DIFFERENT' in r[5] or 'SHORTER' in r[5]))

def bucket(r): return '1-2' if r <= 2 else '3-4' if r <= 4 else '5-8' if r <= 8 else '9-16' if r <= 16 else '17-44' if r <= 44 else '>44'
order = ['1-2', '3-4', '5-8', '9-16', '17-44', '>44']
full = {r[1]: r for r in rows if r[0] == 'list'}
spot = {r[1]: r for r in rows if r[0] == 'spot'}
lat = {r[1]: r for r in rows if r[0] == 'latmin'}
print('== lists by rank after descent (universe / full list equal / full not compared / spot equal / latmin equal)')
tab = collections.defaultdict(lambda: collections.Counter())
for key, o in U.items():
    b = bucket(o['rank_their'])
    for name in (b, 'all', 'M>24' if o['M'] > 24 else 'M<=24', 'ramified' if o['ram'] else 'unramified', 'split' if o['split'] else 'no split', 'phi>200' if o['d'] > 200 else 'phi<=200'):
        t = tab[name]; t['universe'] += 1
        if key in full:
            if full[key][5].startswith('EQUAL'): t['full equal'] += 1
            elif 'DIFFERENT' in full[key][5]: t['full DIFFERENT'] += 1
            else: t['full not compared'] += 1
        if key in spot and spot[key][5].startswith('EQUAL'): t['spot equal'] += 1
        if key in lat and lat[key][5].startswith('EQUAL'): t['latmin equal'] += 1
        if (key in full and full[key][5].startswith('EQUAL')) or (key in spot and spot[key][5].startswith('EQUAL')) or (key in lat and lat[key][5].startswith('EQUAL')): t['any check'] += 1
for name in order + ['M<=24', 'M>24', 'ramified', 'unramified', 'split', 'no split', 'phi<=200', 'phi>200', 'all']:
    t = tab[name]
    print('   %-10s universe %4d | full equal %4d | full not compared %3d | spot equal %3d | latmin equal %3d | any check %4d | DIFFERENT %d' % (name, t['universe'], t['full equal'], t['full not compared'], t['spot equal'], t['latmin equal'], t['any check'], t['full DIFFERENT']))
nel = sum(int(r[4]) for r in full.values() if r[5].startswith('EQUAL') and r[4].isdigit())
print('   elements in the lists compared in full:', nel, '; empty lists among them:', sum(1 for r in full.values() if r[5].startswith('EQUAL') and r[4] == '0'))
print('   largest M compared in full:', max(int(k[1:].split(',')[0]) for k, r in full.items() if r[5].startswith('EQUAL')), '; largest phi:', max(U[k]['d'] for k, r in full.items() if r[5].startswith('EQUAL')), '; largest rank:', max(U[k]['rank_their'] for k, r in full.items() if r[5].startswith('EQUAL')))
nc = [(k, r[3], r[4]) for k, r in full.items() if not r[5].startswith('EQUAL')]
print('   full not compared:', nc[:12])
print('== spot lines')
tot = collections.Counter()
for r in spot.values():
    m = re.search(r'(\d+) ideals: (\d+) equal, (\d+) different, (\d+) timeout; (\d+) solutions', r[4])
    if m:
        tot['lists'] += 1; tot['ideals'] += int(m.group(1)); tot['equal'] += int(m.group(2)); tot['different'] += int(m.group(3)); tot['timeout'] += int(m.group(4)); tot['solutions'] += int(m.group(5))
        tot['closure fails'] += 'FAILS' in r[4]
    else: tot['target did not finish'] += 1
print('  ', dict(tot))
print('   ranks:', sorted(collections.Counter(U[k]['rank_their'] for k, r in spot.items() if r[5].startswith('EQUAL')).items()))
print('== latmin lines')
tot = collections.Counter()
for r in lat.values():
    m = re.search(r'(\d+) lattices re-enumerated exactly: (\d+) equal, (\d+) different; skipped: (\d+) my cap, (\d+) cut by the target; (\d+) vectors', r[4])
    if m: tot['lists'] += 1; tot['lattices'] += int(m.group(1)); tot['equal'] += int(m.group(2)); tot['different'] += int(m.group(3)); tot['my cap'] += int(m.group(4)); tot['target cut'] += int(m.group(5)); tot['vectors'] += int(m.group(6))
print('  ', dict(tot))
print('   ranks:', sorted(collections.Counter(U[k]['rank_their'] for k in lat).items()))
print('== rows by idea group')
g = collections.defaultdict(collections.Counter)
seen = set()
for r in rows:
    if r[0] != 'row': continue
    rid = r[1].split(' ')[0]
    grp = r[2].split('; ')[1]
    a4part = '(A4 part)' in r[1]
    if a4part: g[grp]['A4 part confirmed'] += r[5] == 'EQUAL'; continue
    g[grp]['tried'] += 1
    g[grp]['none (equal)'] += r[5] == 'EQUAL'
    g[grp]['set (DIFFERENT)'] += r[5] == 'DIFFERENT'
    g[grp]['not decided'] += r[5].startswith('not')
for k in sorted(g): print('   %-22s' % k, dict(g[k]))
tot = collections.Counter()
for k in g:
    for a, b in g[k].items(): tot[a] += b
print('   total', dict(tot))
ids = {r[1].split(' ')[0] for r in rows if r[0] == 'row' and r[5] == 'EQUAL'}
newids = {r[1].split(' ')[0] for r in rows if r[0] == 'row' and r[5] == 'EQUAL' and ' new;' in r[2]}
print('   distinct rows decided none by me:', len(ids), '; of them new against the join:', len(newids))
print('== a1row lines')
tot = collections.Counter()
for r in rows:
    if r[0] != 'a1row': continue
    m = re.search(r'(\d+) lattice lists replayed: (\d+) equal, (\d+) different, (\d+) timeout \(max rank (\d+)\)', r[4])
    tot['rows'] += 1; tot['target none again'] += r[3].startswith('none')
    if m: tot['lattices'] += int(m.group(1)); tot['equal'] += int(m.group(2)); tot['different'] += int(m.group(3)); tot['timeout'] += int(m.group(4)); tot['maxrank'] = max(tot['maxrank'], int(m.group(5)))
    for w in ('join empty', 'no contraction', 'no channel', 'undecided', 'error'):
        if w in r[3]: tot['target: ' + w] += 1
print('  ', dict(tot))
print('== variant lines')
tot = collections.Counter()
for r in rows:
    if r[0] != 'variant': continue
    tot['lists'] += 1
    for part in r[6].split(' | '):
        name = part.split(':')[0]
        res = 'equal' if ': equal' in part else ('timeout' if 'timeout' in part else 'DIFFERENT')
        tot[name + ' ' + res] += 1
print('  ', dict(tot))
print('== sets:', sum(1 for r in rows if r[0] == 'set'), 'valid', sum(1 for r in rows if r[0] == 'set' and r[5] == 'EQUAL'), 'new', sum(1 for r in rows if r[0] == 'set' and ', new' in r[2]))
