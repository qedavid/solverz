"""RL2 control: for exists rows and known objects with two eligible rigid quotients nu1 != nu2 (neither contains the
other) inside mu = max(nu1, nu2), |H~| <= 120: write all RL2 jobs; a (row, mu, nu1, nu2) group all-NONE = false kill."""
import itertools, math, glob, os
import mine, gen, mk_rl2
from ctl_known import load  # loader only (main() guarded below)

T = mine.table()
cands = []
for i, r in T.items():
    if r["status"] == "exists":
        cands.append((i, mine.parse_key(r["key"])))
for p in sorted(glob.glob(mine.WT + "/objects/O*.txt")):
    fac, v, k, lam, D = load(p)
    if v <= 1000: cands.append((os.path.basename(p)[:-4], (v, k, lam, fac)))
out = open("jobs/ctl_rl2.txt", "w", encoding="utf-8"); ng = 0; nj = 0
for name, (v, k, lam, fac) in cands:
    n = k - lam
    if mine.isqrt_exact(n) is None or n < 4 or mine.isqrt_exact(k + lam * (v - 1)) is None: continue
    C = gen.coords(fac)
    el = [nu for nu in itertools.product(*[range(e + 1) for (_, e) in C]) if gen.rigid_ok(gen.build(C, nu)[1], n)
          and mine.isqrt_exact(n) <= 2 * (v // math.prod(gen.build(C, nu)[1]))]
    for a, b in itertools.combinations(el, 2):
        if all(x <= y for x, y in zip(a, b)) or all(y <= x for x, y in zip(a, b)): continue
        mu = tuple(max(x, y) for x, y in zip(a, b))
        if math.prod(gen.build(C, mu)[1]) > 120: continue
        J = mk_rl2.jobs_rl2(name, mu, a, b, None, (v, k, lam, fac))
        if not J: continue
        ng += 1
        for j in J:
            x = j.split(";"); x[1] = f"G={''.join(map(str, mu))}/{''.join(map(str, a))}/{''.join(map(str, b))}|" + x[1]
            out.write(";".join(x) + "\n"); nj += 1
print("groups", ng, "jobs", nj)
