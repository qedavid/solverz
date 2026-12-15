import os, re, sys, csv, collections
sys.stdout.reconfigure(encoding="utf-8")
U = sys.argv[1]
files = set()
for dp, dn, fn in os.walk(os.path.join(U, 'SignedDifferenceSets')):
    for f in fn: files.add(os.path.relpath(os.path.join(dp, f), U).replace(os.sep, '/'))
lean = {f for f in files if f.endswith('.lean')}
print('files', len(files), 'lean', len(lean), 'non-lean', sorted(files - lean))
def imports(f):
    s = open(os.path.join(U, f), encoding='utf-8').read()
    return re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(SignedDifferenceSets[\w.]*)', s, re.M)
seen = set(); stack = ['SignedDifferenceSets']
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    p = m.replace('.', '/') + '.lean'
    if not os.path.exists(os.path.join(U, p)): print('MISSING module', m); continue
    stack += imports(p)
mods = {m.replace('.', '/') + '.lean' for m in seen} - {'SignedDifferenceSets.lean'}
print('closure modules', len(seen), 'shipped not in closure', sorted(lean - mods)[:20], 'closure not shipped', sorted(mods - lean)[:20])
# csv duplicates by (iso group, k, lam)
rows = list(csv.DictReader(open(os.path.join(U, 'cases.csv'), encoding='utf-8', newline='')))
c = collections.Counter(r['gordon_key'] for r in rows if r['gordon_key'])
print('dup keys', [k for k, n in c.items() if n > 1])
