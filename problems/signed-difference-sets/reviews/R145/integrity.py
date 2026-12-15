import os, sys, zipfile, hashlib, subprocess
sys.stdout.reconfigure(encoding="utf-8")
Z = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/upload/signed-difference-sets-lean-v1.0.zip'
U = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked'
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
zf = zipfile.ZipFile(Z)
names = [i.filename for i in zf.infolist() if not i.is_dir()]
print('zip entries', len(names), 'dirs', sum(i.is_dir() for i in zf.infolist()))
top = sorted({n.split('/')[0] for n in names}); print('top-level', top[:20])
disk = set()
for dp, dn, fn in os.walk(U):
    for f in fn: disk.add(os.path.relpath(os.path.join(dp, f), U).replace(os.sep, '/'))
print('zip-only', sorted(set(names) - disk)[:10], 'disk-only', sorted(disk - set(names))[:10])
diff = [n for n in names if n in disk and zf.read(n) != open(os.path.join(U, n), 'rb').read()]
print('content differs', diff[:10])
# upload README/csv equal to zipped ones
for f in ('README.md', 'cases.csv'):
    print(f, 'upload==zip', open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/upload/' + f, 'rb').read() == zf.read(f))
print('sha256 zip', hashlib.sha256(open(Z, 'rb').read()).hexdigest())
# Lean files vs snapshot commit
tree = subprocess.run(['git', '-C', W, 'ls-tree', '-r', '--name-only', 'af57786f', 'problems/signed-difference-sets/lean/'], capture_output=True, text=True).stdout.split()
pref = 'problems/signed-difference-sets/lean/'
snap = {p[len(pref):] for p in tree}
lean = [n for n in names if n.endswith('.lean') or n.startswith('SignedDifferenceSets/')]
missing = [n for n in lean if n not in snap]
print('shipped lean not in snapshot', missing[:10])
bad = []
for n in lean:
    if n in snap:
        b = subprocess.run(['git', '-C', W, 'show', 'af57786f:' + pref + n], capture_output=True).stdout
        if b != zf.read(n): bad.append(n)
print('shipped lean differs from snapshot', len(bad), bad[:10])
for f in ('lean-toolchain', 'lake-manifest.json', 'LICENSE', 'LICENSE-CC-BY-4.0.txt'):
    for cand in (f, pref + f):
        r = subprocess.run(['git', '-C', W, 'show', 'af57786f:' + cand], capture_output=True)
        if r.returncode == 0: print(f, 'from', cand, 'equal', r.stdout == zf.read(f)); break
    else: print(f, 'not in snapshot')
for f in ('lakefile.toml',):
    for cand in (pref + f, f):
        r = subprocess.run(['git', '-C', W, 'show', 'af57786f:' + cand], capture_output=True)
        if r.returncode == 0: print(f, 'snapshot', cand, 'equal', r.stdout == zf.read(f)); print(r.stdout.decode()[:800])
