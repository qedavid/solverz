# The yield filter must not kill any (group, k, lam) that the complete lists or objects/ show to have a set.
import glob, os, re, math
from yield_filter import test_row
OBJ = r'problems/signed-difference-sets/objects'
seen = set()
for f in glob.glob('all_*.txt'):
    inv = tuple(int(x) for x in os.path.basename(f)[4:-4].split('x'))
    for line in open(f):
        p = line.split()
        if len(p) == 3 and p[0] != 'group' and int(p[0]) > int(p[1]): seen.add((inv, int(p[0]), int(p[1])))
for f in glob.glob(OBJ + '/O*.txt'):
    m = re.match(r'(\S+) \((\d+),(\d+),(-?\d+)\)', open(f).readline())
    seen.add((tuple(int(x[1:]) for x in m.group(1).split('x')), int(m.group(3)), int(m.group(4))))
res = {}
for inv, k, lam in sorted(seen):
    st, det = test_row(math.prod(inv), k, lam, list(inv))
    res[st] = res.get(st, 0) + 1
    if st != 'na': print(inv, k, lam, st, det)
print(len(seen), 'parameter sets with a set;', res)
