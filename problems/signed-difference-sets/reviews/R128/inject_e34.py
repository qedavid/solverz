"""Positive control (own driver): for a known SDS D, its contraction and one channel per order u must lie in E34's
exact lists (xenum path, then xspec path), up to the normalisations (V-translate, sign, root of unity of order 2u).
My own U x V split, my own V isomorphism (lists are invariant under Aut(V)), my own characters of U."""
import os, sys, itertools, math, random, time, inspect, json
import numpy as np
sys.path.insert(0, os.path.abspath("../../experiments/E34"))
import xlists as XL
import xspec
J = XL.J
src = inspect.getsource(XL.channel_list)
src = src.replace("def channel_list(", "def channel_list_full(").replace("return info, int(len(allX))", "return info, allX") \
         .replace("return info, 0", "return info, np.zeros((0, nV, d), dtype=np.int64)")
exec(src, XL.__dict__)
SETS = r"F:\WIN_DATA\Documents\Coding\solverz\problems\signed-difference-sets\scratch\ideator\2026-11-15-structure\sets.tsv"
sets = {l.split("\t")[0]: l.rstrip("\n").split("\t") for l in open(SETS, encoding="utf-8")}
def vp(a, p):
    e = 0
    while a % p == 0: a //= p; e += 1
    return e
def run(rid, sec):
    _, key, dig = sets[rid][:3]
    inv, k, lam = J.parse_key(key); row = J.Row(inv, k, lam)
    if not row.P or row.nV == 1: return dict(id=rid, key=key, skip="na")
    Up = set(J.prime_factors(row.nU))
    b = [math.prod(p ** vp(a, p) for p in Up) for a in inv]; c = [a // bb for a, bb in zip(inv, b)]
    elems = list(itertools.product(*[range(a) for a in inv]))
    Dv = [{"+": 1, "-": -1, "0": 0}[ch] for ch in dig]
    assert len(Dv) == len(elems) and sum(map(abs, Dv)) == k
    Vm = [x for x in c if x > 1]; ci = [i for i, x in enumerate(c) if x > 1]
    Vm_el = list(itertools.product(*[range(x) for x in Vm]))
    Um_el = list(itertools.product(*[range(x) for x in b]))
    # isomorphism row.vel (prod Z_vinv) -> V_mine: random generators of the right orders until bijective
    def order(e): return math.lcm(*[x // math.gcd(x, y) if y else 1 for x, y in zip(Vm, e)]) if e else 1
    random.seed(1)
    for _ in range(100000):
        gens = [random.choice([e for e in Vm_el if order(e) == o]) for o in row.vinv]
        img = {}
        for hv in row.vel:
            img[hv] = tuple(sum(y * g[j] for y, g in zip(hv, gens)) % Vm[j] for j in range(len(Vm)))
        if len(set(img.values())) == row.nV: break
    else: return dict(id=rid, skip="no iso")
    vidx = {img[hv]: i for i, hv in enumerate(row.vel)}
    uidx = {x: i for i, x in enumerate(Um_el)}
    D = np.zeros((len(Um_el), row.nV), dtype=np.int64)
    for g, s in zip(elems, Dv):
        D[uidx[tuple(gi % bb for gi, bb in zip(g, b))], vidx[tuple(g[i] % c[i] for i in ci)]] = s
    out = dict(id=rid, key=key, U=b, V=row.vinv)
    # contraction: some V-translate of +-c is in the s > 0 list
    cvec = D.sum(axis=0); cvec = cvec if cvec.sum() > 0 else -cvec
    try:
        L = XL.contraction_list(row, time.time() + sec, both_signs=False)
        Ls = {tuple(x) for x in L}
        out["contr"] = (len(L), any(tuple(cvec[row.addV[a]]) in Ls for a in range(row.nV)))
    except Exception as e: out["contr"] = repr(e)[:60]
    E = math.lcm(*b)
    for u in sorted({cl["u"] for cl in row.classes()}):
        d = J.phi(u)
        cands = [a for a in itertools.product(*[range(x) for x in b]) if math.lcm(*[x // math.gcd(x, y) if y else 1 for x, y in zip(b, a)]) == u]
        a = cands[0]
        ex = [(sum(ai * xi * (E // bi) for ai, xi, bi in zip(a, x, b)) % E) // (E // u) for x in Um_el]
        raw = np.zeros((row.nV, u), dtype=np.int64)
        for xi, e in enumerate(ex): raw[:, e] += D[xi]
        X = raw @ J.redmat(u)
        assert XL.exact_channel(row, u, X, row.n), "my channel image is not a solution"
        # root-of-unity multiples of +-X (order 2u), in reduced coordinates
        mults = []
        for sg in (1, -1):
            for j in range(u):
                r2 = np.roll(raw, j, axis=1) * sg
                mults.append(r2 @ J.redmat(u))
        res = {}
        for eng in ("xenum", "spec"):
            try:
                if eng == "xenum": allX = XL.channel_list_full(row, u, time.time() + sec)[1]
                else:
                    cl = next(cc for cc in row.classes() if cc["u"] == u)
                    ok, allX, info = xspec.S.channel_list_spec(row, cl, time.time() + sec, dict(J.CAPS))
                    if not ok: raise XL.Cut("spec cut")
                keys = {x.tobytes() for x in np.ascontiguousarray(allX)}
                hit = any(np.ascontiguousarray(m.astype(np.int64)).tobytes() in keys for m in mults)
                res[eng] = (len(allX), hit)
            except Exception as e: res[eng] = repr(e)[:50]
        out[u] = res
    return out
sec = float(sys.argv[1])
for rid in sys.argv[2:]:
    print(json.dumps(run(rid, sec), default=str), flush=True)
