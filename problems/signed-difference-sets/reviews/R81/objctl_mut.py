# Positive control: on every stored object with gcd(v, n) = 1 and M != 1 (v <= VMAX), the true image of the M-fixed translate
# on G/K must be among the survivors of ref.images, for every start K and every subgroup over it with |G/K| <= HMAX.
import sys, os, re, glob, math, collections, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_mut as ref
OBJ = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/objects"
VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 500
HMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 50

def parse(fn):
    L = open(fn, encoding="utf-8").read().split("\n")
    mm = re.match(r"^\s*((?:C\d+)(?:\s*x\s*C\d+)*)\s*\((\d+),\s*(\d+),\s*(-?\d+)\)", L[0])
    if not mm: return None
    grp = [int(x) for x in re.findall(r"C(\d+)", mm.group(1))]
    v, k, lam = int(mm.group(2)), int(mm.group(3)), int(mm.group(4))
    D = {}
    for ln in L[1:]:
        t = ln.split()
        if len(t) < 2: continue
        D[tuple(int(a) % m for a, m in zip(t[:-1], grp))] = 1 if t[-1] == "+" else -1
    return grp, v, k, lam, D

def fixed_translate(G, M, D):
    # brute force: try every translate a and sign; return one fixed by all of M with positive sum
    s = sum(D.values()); sg = 1 if s > 0 else -1
    for a in G.elts:
        E = {G.add(x, a): q * sg for x, q in D.items()}
        if all(E.get(G.smul(u, x), 0) == q for u in M for x, q in E.items()): return E
    return None

def starts(G, M):
    out = set()
    for t in M:
        if t == 1: continue
        K = frozenset(G.smul(t - 1, x) for x in G.elts)
        F = frozenset(x for x in G.elts if G.smul(t, x) == x)
        out.add(K); out.add(F)
    for d in range(2, G.e):
        if G.e % d == 0: out.add(frozenset(G.smul(d, x) for x in G.elts))
    return [K for K in out if 1 < len(K) < G.v]

if __name__ == "__main__":
    cnt = collections.Counter()
    for fn in sorted(glob.glob(OBJ + "/O*.txt"), key=lambda f: int(re.findall(r"\d+", os.path.basename(f))[0])):
        o = parse(fn)
        if o is None: cnt["unparsed"] += 1; continue
        grp, v, k, lam, D = o; n = k - lam
        if n <= 1 or math.gcd(v, n) != 1 or v > VMAX: continue
        G = ref.Group(grp); M = ref.mult_group(n, G.e)
        if len(M) == 1: continue
        # verify SDS
        assert len(D) == k
        for g in G.elts:
            if g == G.zero: continue
            assert sum(q * D.get(G.add(x, g), 0) for x, q in D.items()) == lam, fn
        E = fixed_translate(G, M, D)
        if E is None: cnt["NO FIXED TRANSLATE"] += 1; print("NOFIX", fn); continue
        s = sum(E.values()); cnt["objects"] += 1
        Ks = set()
        for K0 in starts(G, M):
            for K in ref.subgroups_over(G, K0):
                if 1 < v // len(K) <= HMAX: Ks.add(K)
        for K in Ks:
            L = ref.Level(G, K, M)
            Y = [0] * L.nH
            for x, q in E.items(): Y[L.lab[x]] += q
            surv, info = ref.images(G, M, K, n, lam, s, k, cap=300000, solcap=20000)
            if surv is None: cnt["capped"] += 1; continue
            if Y in surv: cnt["true image found"] += 1
            else: cnt["TRUE IMAGE MISSING"] += 1; print("MISSING", fn, grp, v // len(K), info, flush=True)
        print(os.path.basename(fn), grp, v, k, lam, len(M), len(Ks), dict(cnt), flush=True)
    print(dict(cnt))
