"""Controls (every cyclic exists row with v prime, gcd(v, n) = 1, <= 5e7 candidates) must FIND; then the targets."""
import csv, math, re, sys, time, importlib.util
spec = importlib.util.spec_from_file_location("ox", "orbit_exhaust.py")
ox = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ox)
W = sys.argv[1]
mode = sys.argv[2]
rows = {r["id"]: r for r in csv.DictReader(open(W, encoding="utf-8"))}
if mode == "controls":
    ids = []
    for r in rows.values():
        m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[(\d+)\]\)$", r["key"])
        if r["status"] != "exists" or not m:
            continue
        v, k, lam, g = map(int, m.groups())
        n = k - lam
        if g != v or n <= 0 or v < 5 or math.gcd(v, n) != 1 or not all(v % p for p in range(2, math.isqrt(v) + 1)):
            continue
        n_, s, M, d, orb = ox.setup(v, k, lam)
        tot = sum(math.comb(len(orb), mm) * math.comb(mm, x) for (_, mm, _, x) in ox.plans(v, k, s, d, len(orb)))
        if tot <= 5e7:
            ids.append((tot, r["id"]))
    ids = [i for _, i in sorted(ids)]
else:
    ids = sys.argv[3].split(",")
bad = 0
for i in ids:
    v, k, lam = map(int, re.match(r"SDS\((\d+),(\d+),(-?\d+),", rows[i]["key"]).groups())
    t0 = time.time()
    print(i, rows[i]["status"], end=" ", flush=True)
    found = ox.run(v, k, lam)
    print("  %s %.1fs" % ("FOUND" if found else "NONE", time.time() - t0), flush=True)
    if mode == "controls" and not found:
        bad += 1
print("controls failing to find:", bad if mode == "controls" else "-")
