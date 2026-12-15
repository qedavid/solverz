# Control: every `exists` row with gcd(v, n) = 1 and M != 1 (stored set or not): ref.images must never return [] on any
# subgroup over a start (K_t, F_t, dG) with |G/K| <= HMAX.
import sys, os, re, csv, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref, objctl
try:
    import ctypes; ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x00004000)
except Exception: pass
ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/"
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
cnt = collections.Counter()
for r in csv.DictReader(open(ROOT + "instances.csv", newline="", encoding="utf-8")):
    if r["status"] != "exists": continue
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d, ]*)\]\)", r["key"])
    v, k, lam = int(m.group(1)), int(m.group(2)), int(m.group(3)); n = k - lam
    grp = [int(x) for x in m.group(4).split(",")] if m.group(4).strip() else []
    if n <= 1 or math.gcd(v, n) != 1 or v > 600: continue
    G, M, n, s = ref.row_setup(grp, v, k, lam)
    if len(M) == 1: continue
    Ks = set()
    for K0 in objctl.starts(G, M):
        for K in ref.subgroups_over(G, K0):
            if 1 < v // len(K) <= HMAX: Ks.add(K)
    res = collections.Counter()
    for K in Ks:
        surv, info = ref.images(G, M, K, n, lam, s, k, cap=300000, solcap=20000)
        if surv is None: res["cap"] += 1
        elif not surv: res["KILL"] += 1; print("FALSE KILL", r["id"], grp, v, k, lam, v // len(K), info, flush=True)
        else: res["pass"] += 1
    cnt["rows"] += 1; cnt["rows with a test"] += 1 if res["pass"] + res["KILL"] else 0
    for a, b in res.items(): cnt[a] += b
    print(r["id"], grp, v, k, lam, len(M), dict(res), flush=True)
print(dict(cnt))
