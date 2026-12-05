# every solver-killed row of status.tsv: the killing quotient is a quotient of the listed H (N | exp H; for
# Z3xZ7xZ7: a Z_3 and two cyclic factors divisible by 7), N | w, and |H| = w
import re, math, sys
sys.path.insert(0, '.')
from r136nt import exponent
bad = 0; n = 0
for line in open("../../scratch/lander/round2/status.tsv").read().splitlines()[1:]:
    c = line.split("\t")
    if not c[13].startswith("solver"): continue
    g = [int(x.strip()[1:]) for x in c[9].split(" x ")]
    w = int(c[4]) // 2
    mo = re.match(r"solver: no pair on (Z[0-9xZ ]+?) \(", c[13])
    quot = [int(x) for x in re.findall(r"Z(\d+)", mo.group(1))]
    ok = math.prod(g) == w and w % math.prod(quot) == 0
    if len(quot) == 1: ok = ok and exponent(g) % quot[0] == 0
    else: ok = ok and sum(1 for x in g if x % 7 == 0) >= 2 and any(x % 3 == 0 for x in g)
    n += 1
    if not ok: bad += 1; print("BAD", c[0], c[4], c[9], quot)
print(f"{n} solver-killed rows; quotient not in H: {bad}")
