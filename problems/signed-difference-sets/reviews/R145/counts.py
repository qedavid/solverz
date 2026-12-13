import csv, re, sys, collections, subprocess, io
sys.stdout.reconfigure(encoding='utf-8')
U = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/upload/'
C = list(csv.DictReader(open(U + 'cases.csv', encoding='utf-8', newline='')))
md = open(U + 'README.md', encoding='utf-8').read()
meta = open('metadata.md', encoding='utf-8').read()
g = [r for r in C if r['gordon_key']]
none = sum(r['answer'] == 'none' for r in g); ex = sum(r['answer'] == 'exists' for r in g); beyond = len(C) - len(g)
print('rows', len(C), 'gordon', len(g), 'none', none, 'exists', ex, 'beyond', beyond, 'sets', sum(r['answer'] == 'exists' for r in C))
print('beyond notes', [r['note'] for r in C if not r['gordon_key']], 'other notes', collections.Counter(r['note'] for r in g))
# README method table
tab = re.findall(r'^\| ([^|]+) \| ([^|]+) \| ([\d,]+) \| ([^|]+) \|$', md, re.M)
cnt = collections.Counter((r['method_family'], r['method']) for r in C)
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
M = list(csv.DictReader(io.StringIO(subprocess.run(['git', '-C', W, 'show', 'af57786f:problems/signed-difference-sets/papers/P2/zenodo/methods.tsv'], capture_output=True).stdout.decode()), delimiter='\t'))
mt = {(m['family'], m['name']): m['credit'] for m in M}
seen = set()
for fam, name, n, cr in tab:
    key = (fam.strip(), name.strip()); seen.add(key)
    if cnt.get(key, 0) != int(n.replace(',', '')): print('COUNT', key, n, cnt.get(key))
    if mt.get(key) != cr.strip(): print('CREDIT', key, cr, mt.get(key))
print('table rows', len(tab), 'sum', sum(int(n.replace(',', '')) for _, _, n, _ in tab))
print('csv methods not in table', [k for k in cnt if k not in seen])
print('empty method rows', cnt.get(('', ''), 0), collections.Counter(r['first_public'][:20] for r in C if not r['method']))
# order of table = order of methods.tsv?
order = [(m['family'], m['name']) for m in M if (m['family'], m['name']) in seen]
print('table order = methods.tsv order', order == [(f.strip(), n.strip()) for f, n, _, _ in tab])
# earlier records table
fpt = re.findall(r'^\| ([^|]+) \| ([\d,]+) \|$', md, re.M)
fc = collections.Counter(r['first_public'] for r in C)
for s, n in fpt:
    if fc.get(s.strip()) != int(n.replace(',', '')): print('FP COUNT', s, n, fc.get(s.strip()))
print('fp table entries', len(fpt), 'non-ours sources in csv', len([s for s in fc if not s.startswith('Schneider') and s != 'this dataset']))
for txt, name in ((md, 'README'), (meta, 'metadata')):
    for num in ('19,390', '18,656', '734', '737', '70,543', '3,218'):
        print(name, num, txt.count(num), end='; ')
    print()
