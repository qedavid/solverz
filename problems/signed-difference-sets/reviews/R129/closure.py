import re, subprocess, sys
from pathlib import Path
L = Path('../../lean')
tracked = set(subprocess.run(['git', 'ls-files', '--full-name', '--', str(L)], capture_output=True, text=True).stdout.split('\n'))
tracked = {Path(t).as_posix() for t in tracked if t}
IMP = re.compile(r'^(?:public )?(?:meta )?import\s+(SignedDifferenceSets\S*)', re.M)
def path(m): return L / (m.replace('.', '/') + '.lean')
def closure(starts):
    seen, todo = set(), list(starts)
    while todo:
        m = todo.pop()
        if m in seen: continue
        seen.add(m)
        todo += IMP.findall(path(m).read_text(encoding='utf-8'))
    return seen
mods = sys.argv[1:]
root = closure(['SignedDifferenceSets'])
for m in mods:
    c = closure([m])
    rel = lambda x: Path('problems/signed-difference-sets/lean', x.replace('.', '/') + '.lean').as_posix()
    untracked = [x for x in c if rel(x) not in tracked]
    mod = subprocess.run(['git', 'status', '--porcelain', '--'] + [str(path(x)) for x in c], capture_output=True, text=True).stdout.strip()
    print(m, 'in root closure:', m in root, '| closure size', len(c), '| untracked:', untracked, '| modified:', mod or 'none')
