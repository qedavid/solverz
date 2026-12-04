import sys, re, collections
sys.path.insert(0, "."); from hits import hits; from turyn import turyn_ds
T = sys.argv[1]; signed = len(sys.argv) > 2
H, tags = hits(T)
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
rows = {}
for line in open(T + "/rows.tsv", encoding="utf-8"):
    if line.startswith("id\t"): continue
    f = line.rstrip("\n").split("\t"); m = KEY.fullmatch(f[1])
    rows[f[0]] = (f[2], int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")])
mine = {r for r, (st, v, k, lam, ms) in rows.items() if st == "open" and turyn_ds(v, k, lam, ms, signed)}
ex = [r for r, (st, v, k, lam, ms) in rows.items() if st == "exists" and turyn_ds(v, k, lam, ms, signed)]
fam = {"C5", "C13", "C14", "C23"}
theirs = {r for r, L in H.items() if any(a in fam for a, b in L)}
print("open rows", sum(1 for x in rows.values() if x[0] == "open"), "classical Turyn kills:", len(mine), "on exists rows:", len(ex))
print("hit by C5/C13/C14/C23:", len(theirs), " both:", len(mine & theirs), " classical only:", len(mine - theirs), " rules only:", len(theirs - mine))
print("all hits:", len(H), " hits not classical-Turyn:", len(set(H) - mine))
print("examples classical only", sorted(mine - theirs)[:5]); print("examples rules only", sorted(theirs - mine)[:5])
