# Direct control of inner_ref.class_table: for each stored set (gcd 1, M != 1), each start K with |G/K| <= 50 and each M-class
# of cosets with <= 9 orbits, the true (class weight, class correlation vector over K \ 0) must be in the table under the true
# coset sum; and the class vectors must add up to (k, lam, ..., lam).
import sys, os, re, glob, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref, inner_ref, objctl
cnt = collections.Counter()
for fn in sorted(glob.glob(objctl.OBJ + "/O*.txt"), key=lambda f: int(re.findall(r"\d+", os.path.basename(f))[0])):
    o = objctl.parse(fn)
    if o is None: continue
    grp, v, k, lam, D = o; n = k - lam
    if n <= 1 or math.gcd(v, n) != 1 or v > 400: continue
    G = ref.Group(grp); M = ref.mult_group(n, G.e)
    if len(M) == 1: continue
    E = objctl.fixed_translate(G, M, D)
    for K in objctl.starts(G, M):
        if v // len(K) > 50: continue
        L = ref.Level(G, K, M); gl = sorted(g for g in K if g != G.zero)
        totw = 0; totT = [0] * len(gl); complete = True
        for j, orb in enumerate(L.classes):
            members = set(orb)
            pts = [x for x in G.elts if L.lab[x] in members]
            w = sum(1 for x in pts if x in E)
            T = tuple(sum(E.get(x, 0) * E.get(G.add(x, g), 0) for x in pts) for g in gl)
            y = sum(E.get(x, 0) for x in pts if L.lab[x] == orb[0])
            totw += w; totT = [a + b for a, b in zip(totT, T)]
            tab = inner_ref.class_table(G, M, L, j, K, gl, maxR=9)
            if tab is None: complete = False; cnt["class over cap"] += 1; continue
            if (w, T) in tab.get(y, ()): cnt["true class data in table"] += 1
            else: cnt["TRUE CLASS DATA MISSING"] += 1; print("MISSING", fn, grp, v // len(K), j, flush=True)
        cnt["sums ok" if totw == k and all(t == lam for t in totT) else "SUMS WRONG"] += 1
    print(os.path.basename(fn), grp, dict(cnt), flush=True)
print(dict(cnt))
