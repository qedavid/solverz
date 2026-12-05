# Recompute the ideator's Angle 1 kills with ref.py: from the reported start (K_t = (t-1)G, F_t or dG) and death level d,
# try every subgroup K over the start with |G/K| = d (then every other subgroup over the start with |G/K| <= d) until one has
# no surviving image. Usage: killchk.py <rows.tsv> <out.tsv> [cap] [ids,...]
import sys, os, re, ast, math, collections, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref
try:
    import ctypes; ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x00004000)
except Exception: pass
ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/"

def load(path):
    rows = []
    for i, ln in enumerate(open(ROOT + path, encoding="utf-8")):
        f = ln.rstrip("\n").split("\t")
        if i == 0: continue
        if "angle1_rows" in path:
            if f[8] != "kill": continue
            m = re.match(r"([KFd])(\d+): dies on (\d+) points", f[9])
            rows.append(dict(id=f[0], v=int(f[2]), k=int(f[3]), lam=int(f[4]), grp=json.loads(f[6]), Mlen=int(f[7]),
                             kind=m.group(1), t=int(m.group(2)), d=int(m.group(3))))
        else:
            res = ast.literal_eval(f[7])
            rows.append(dict(id=f[0], v=int(f[1]), k=int(f[2]), lam=int(f[3]), grp=json.loads(f[5]), Mlen=int(f[6]),
                             kind="K", t=res[0], d=res[4][-1][0]))
    return rows

def start(G, kind, t):
    if kind == "K": return frozenset(G.smul(t - 1, x) for x in G.elts)
    if kind == "F": return frozenset(x for x in G.elts if G.smul(t, x) == x)
    return frozenset(G.smul(t, x) for x in G.elts)

if __name__ == "__main__":
    rows = load(sys.argv[1]); out = open(sys.argv[2], "a", encoding="utf-8")
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 2_000_000
    want = set(sys.argv[4].split(",")) if len(sys.argv) > 4 else None
    for r in rows:
        if want and r["id"] not in want: continue
        t0 = time.time()
        G, M, n, s = ref.row_setup(r["grp"], r["v"], r["k"], r["lam"])
        note = "" if len(M) == r["Mlen"] else "M-SIZE-DIFFERS(%d vs %d)" % (len(M), r["Mlen"])
        if r["kind"] in "KF" and r["t"] % G.e not in M: note += " t-NOT-IN-M"
        K0 = start(G, r["kind"], r["t"])
        subs = ref.subgroups_over(G, K0)
        cand = sorted([K for K in subs if r["v"] // len(K) == r["d"]], key=lambda K: sorted(K))
        cand += sorted([K for K in subs if 1 < r["v"] // len(K) < r["d"]], key=lambda K: (-len(K), sorted(K)))
        verdict = "NOT CONFIRMED"; how = []
        for K in cand:
            surv, info = ref.images(G, M, K, n, r["lam"], s, r["k"], cap=cap)
            how.append((r["v"] // len(K), "cap" if surv is None else len(surv), info["trace"], info["nodes"]))
            if surv is not None and not surv:
                verdict = "confirmed"; break
        if verdict != "confirmed" and any(h[1] == "cap" for h in how): verdict = "capped"
        line = "\t".join(map(str, (r["id"], r["v"], r["k"], r["lam"], r["grp"], r["kind"] + str(r["t"]), r["d"], verdict, note, how[-1] if how else None, len(how), round(time.time() - t0, 1))))
        out.write(line + "\n"); out.flush(); print(line, flush=True)
