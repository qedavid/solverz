# R1 is an identity for any M-invariant D: for g in F, c_D(g) = c_{D|F}(g) (mod m), weight and sum likewise.
# Test it with random M-invariant D on the group of every row whose kill uses (t, F, m), full-group sums.
import sys, os, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grp import *
random.seed(1)
rows = load_rows()
kill_t = {}
for ln in open(sys.argv[1]):
    t = ln.split()
    if t[-1] == 'count=0' and t[0] not in kill_t: kill_t[t[0]] = int(t[1].split('=')[1])
bad = tested = 0
for rid, t in kill_t.items():
    r = rows[rid]; grp = r['grp']; M, probs = restriction_problems(grp, r['n'])
    p = [q for q in probs if t in powers(q['t'], lcm_list(grp))][0]
    F, m = p["F"], p["m"]*2; G = elements(grp)
    # M-orbits on G
    orb = {}; reps = []
    for x in G:
        if x in orb: continue
        o = {act(u, x, grp) for u in M}
        for y in o: orb[y] = len(reps)
        reps.append(x)
    for trial in range(3):
        val = [random.choice((0, 1, -1)) for _ in reps]
        D = {x: val[orb[x]] for x in G}
        idx = {x: i for i, x in enumerate(F)}
        ok = (sum(D[x] ** 2 for x in G) - sum(D[x] ** 2 for x in F)) % m == 0
        ok &= (sum(D.values()) - sum(D[x] for x in F)) % m == 0
        for g in F:
            full = sum(D[x] * D[add(x, g, grp)] for x in G)
            res = sum(D[x] * D[add(x, g, grp)] for x in F)
            ok &= (full - res) % m == 0
        tested += 1
        if not ok: bad += 1; print('IDENTITY FAILS', rid, t, len(F), m)
print('rows', len(kill_t), 'random tests', tested, 'failures', bad)
