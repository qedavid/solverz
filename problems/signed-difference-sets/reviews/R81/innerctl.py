# Positive control for inner_ref: on stored objects (gcd(v, n) = 1, M != 1) every start K must give "pass" (or a cap).
import sys, os, re, glob, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref, inner_ref, objctl
inner_ref.MAXR = 9
cnt = collections.Counter()
for fn in sorted(glob.glob(objctl.OBJ + "/O*.txt"), key=lambda f: int(re.findall(r"\d+", os.path.basename(f))[0])):
    o = objctl.parse(fn)
    if o is None: continue
    grp, v, k, lam, D = o; n = k - lam
    if n <= 1 or math.gcd(v, n) != 1 or v > 400: continue
    G = ref.Group(grp); M = ref.mult_group(n, G.e)
    if len(M) == 1: continue
    seen = set()
    for t in M:
        if t == 1: continue
        for kind in "KF":
            K = inner_ref.start(G, kind, t)
            if K in seen or not (1 < len(K) < v) or v // len(K) > 50: continue
            seen.add(K)
            res = inner_ref.run(grp, v, k, lam, kind, t, cap=500000)
            cnt[res[0]] += 1
            if res[0] == "kill2": print("FALSE KILL", fn, grp, v, k, lam, kind, t, res, flush=True)
    print(os.path.basename(fn), grp, v, k, lam, dict(cnt), flush=True)
print(dict(cnt))
