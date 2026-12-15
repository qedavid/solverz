"""General-v exhaust: controls (every cyclic exists row, gcd(v, n) = 1, n > 0, <= LIMIT candidates) must FIND; targets."""
import csv, contextlib, io, math, re, sys, time, importlib.util
spec = importlib.util.spec_from_file_location("gx", "general_exhaust.py")
gx = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gx)
W, mode = sys.argv[1], sys.argv[2]
rows = {r["id"]: r for r in csv.DictReader(open(W, encoding="utf-8"))}


def vkl(r):
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[(\d+)\]\)$", r["key"])
    return tuple(map(int, m.groups())) if m else None


if mode == "controls":
    LIMIT = float(sys.argv[3])
    ids = []
    for r in rows.values():
        x = vkl(r)
        if r["status"] != "exists" or not x:
            continue
        v, k, lam, g = x
        n = k - lam
        if g != v or n <= 0 or v < 5 or math.gcd(v, n) != 1:
            continue
        if len(gx.setup(v, k, lam)[3]) > 50:  # many orbits: plan enumeration explodes, out of scope
            continue
        with contextlib.redirect_stdout(io.StringIO()) as buf:
            gx.run(v, k, lam, count_only=True)
        tot = int(buf.getvalue().split("candidates=")[1])
        if tot <= LIMIT:
            ids.append((tot, r["id"]))
    ids = [i for _, i in sorted(ids)]
else:
    ids = sys.argv[3].split(",")
bad = []
for i in ids:
    v, k, lam, g = vkl(rows[i])
    t0 = time.time()
    print(i, rows[i]["status"], end=" ", flush=True)
    found = gx.run(v, k, lam)
    print("  %s %.1fs" % ("FOUND" if found else "NONE", time.time() - t0), flush=True)
    if mode == "controls" and not found:
        bad.append(i)
print("controls run: %d, failing to find: %s" % (len(ids), bad) if mode == "controls" else "done")
