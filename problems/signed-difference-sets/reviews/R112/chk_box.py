import sys, re, random, collections
sys.path.insert(0, "."); from hits import hits; from box import kill
T, mode, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
H, _ = hits(T)
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
rows = {}
for line in open(T + "/rows.tsv", encoding="utf-8"):
    if line.startswith("id\t"): continue
    f = line.rstrip("\n").split("\t"); m = KEY.fullmatch(f[1]); rows[f[0]] = (int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")])
fam = {"C5", "C13", "C14"}
cand = sorted(r for r, L in H.items() if any(a in fam for a, b in L))
random.seed(7); sample = random.sample(cand, min(N, len(cand)))
bad = []
for r in sample:
    v, k, lam, ms = rows[r]
    w = kill(v, k, lam, ms, mode == "ds")
    if not w: bad.append(r)
    print(r, w, flush=True)
print(f"{T}: C5/C13/C14 hits {len(cand)}, sampled {len(sample)}, independently confirmed {len(sample)-len(bad)}, not confirmed {bad[:10]}")
