"""Stratified sample of the join's none rows (seed 20261116): strata = reason x (|U| >= 16 or not)."""
import random, math
R = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
rows = [l.split("\t") for l in open(R, encoding="utf-8").read().splitlines()[1:]]
def nU(s): return math.prod(int(x) for x in s.split("x"))
def cat(reason):
    if reason.startswith("no contraction"): return "contraction"
    if reason.startswith("no channel"): return "single"
    if reason.startswith("partial"): return "partial"
    if reason.startswith("join empty"): return "join"
    return "?"
strata = {}
for r in rows:
    if r[5] != "none": continue
    big = nU(r[3]) >= 16
    strata.setdefault((cat(r[6]), big), []).append(r)
want = {("join", True): 22, ("partial", True): 14, ("single", True): 6, ("contraction", True): 3,
        ("join", False): 6, ("partial", False): 4, ("single", False): 8, ("contraction", False): 6}
rng = random.Random(20261116)
out = []
for key in sorted(strata):
    pool = strata[key]
    k = min(want.get(key, 0), len(pool))
    pick = rng.sample(pool, k)
    print(key, "pool", len(pool), "picked", k)
    out += [(p[0], p[1], key[0], "big" if key[1] else "small") for p in pick]
with open("sample.tsv", "w") as f:
    f.write("id\tkey\tstratum\tsize\n")
    for o in out: f.write("\t".join(o) + "\n")
print(len(out))
