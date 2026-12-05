"""Refuter's own check of C109 from objects/ (numpy-free). For every object: SDS check, all g with
D(x) = D(-x-g) (+) and D(x) = -D(-x-g) (-), s = sum D, Johnsen's conditions, and m | gcd(v, s) when n = m^2."""
import csv, itertools, math, re, sys
from pathlib import Path
P = Path(__file__).resolve().parents[2]
HEAD = re.compile(r"^\s*([C\dx]+)\s*\((-?\d+),\s*(-?\d+),\s*(-?\d+)\)")
meth = {r["object"] for r in csv.DictReader(open(P/"papers/P2/data/existence/methods.tsv", encoding="utf-8"), delimiter="\t")}
st = {r["object"]: r for r in csv.DictReader(open(P/"papers/P2/data/existence/structure.tsv", encoding="utf-8"), delimiter="\t")}
res = []
for p in sorted((P/"objects").glob("O*.txt"), key=lambda p: int(p.stem[1:])):
    L = p.read_text(encoding="utf-8").splitlines()
    mm = HEAD.match(L[0])
    if not mm: print("skip", p.name); continue
    sh = tuple(int(a[1:]) for a in mm[1].split("x")); v, k, lam = map(int, mm.group(2, 3, 4))
    D = {}
    for line in L[1:]:
        q = line.split()
        if q: D[tuple(int(c) % a for c, a in zip(q[:-1], sh))] = 1 if q[-1] == "+" else -1
    G = list(itertools.product(*[range(a) for a in sh])); assert len(G) == v
    idx = {g: i for i, g in enumerate(G)}
    f = [D.get(g, 0) for g in G]
    add = lambda x, y: tuple((a+b) % s for a, b, s in zip(x, y, sh))
    neg = lambda x: tuple((-a) % s for a, s in zip(x, sh))
    supp = list(D)
    # SDS check via autocorrelation on support
    from collections import Counter
    c = Counter()
    for x in supp:
        for y in supp:
            c[tuple((b-a) % s for a, b, s in zip(x, y, sh))] += D[x]*D[y]
    ok = len(D) == k and all(c.get(g, 0) == lam for g in G if any(g))
    s = sum(D.values())
    gp = [g for g in G if all(f[idx[neg(add(x, g))]] == e for x, e in D.items())]
    gm = [g for g in G if all(f[idx[neg(add(x, g))]] == -e for x, e in D.items())]
    elem2 = all(a == 2 for a in sh)
    s1 = sum(a % 2 == 0 for a in sh)
    n = k - lam; m = math.isqrt(n) if n >= 0 else -1
    res.append(dict(o=p.stem, sh=sh, v=v, k=k, lam=lam, ok=ok, s=s, gp=len(gp), gm=len(gm), elem2=elem2, s1=s1, n=n, m=m,
                    inS=p.stem in meth, tsv=st.get(p.stem, {}).get("minus1_mult"), mt=st.get(p.stem, {}).get("M_minus_t")))
bad = [r["o"] for r in res if not r["ok"]]
print("objects", len(res), "not SDS", bad)
print("neg-multiplier -1 (D(x) = -D(-x-g)):", [(r["o"], r["v"], r["k"], r["lam"]) for r in res if r["gm"]])
for pop, name in ((res, "objects/"), ([r for r in res if r["inS"]], "S = methods.tsv")):
    M = [r for r in pop if r["gp"]]
    H = [r for r in M if 0 < r["lam"] < r["k"] < r["v"] - 1]
    def cnt(rs):
        par = sum(r["v"] % 2 == 0 and r["lam"] % 2 == 0 and r["s1"] >= 2 for r in rs)
        sq = [r for r in rs if r["m"]*r["m"] == r["n"]]
        gcd = sum(not (r["m"]*r["m"] == r["n"] and math.gcd(r["v"], r["k"], r["lam"]) % r["m"] == 0) for r in rs)
        rank = sum(2**r["s1"] * r["lam"] < r["k"] + r["lam"] for r in rs)
        both = sum((2**r["s1"]*r["lam"] < r["k"]+r["lam"]) and not (math.gcd(r["v"], r["k"], r["lam"]) % r["m"] == 0) for r in rs)
        return len(rs), par, gcd, rank, both
    print(name, "| -1 mult:", len(M), "| in hyp:", len(H), "| elem-abelian-2 in hyp:", sum(r["elem2"] for r in H))
    print("  all (hyp, parity, gcd-viol, rank-viol, rank&gcd):", cnt(H))
    print("  exp>2      :", cnt([r for r in H if not r["elem2"]]))
    print("  elem2      :", cnt([r for r in H if r["elem2"]]))
    print("  outside hyp:", [(r["o"], r["v"], r["k"], r["lam"]) for r in M if r not in H])
# sketch: m | v D(x) - s for every x  <=> (0<k<v) m | gcd(v, s)
M = [r for r in res if r["gp"]]
print("m | gcd(v,s) on -1 mult with n square:", sum(1 for r in M if r["m"]*r["m"] == r["n"]),
      "fails:", [(r["o"], r["v"], r["k"], r["lam"], r["s"], r["m"]) for r in M if r["m"]*r["m"] == r["n"] and math.gcd(r["v"], r["s"]) % r["m"]])
print("n nonsquare:", [(r["o"], r["n"]) for r in M if r["m"]*r["m"] != r["n"]])
print("tsv flags among elem2:", sorted({r["tsv"] for r in res if r["elem2"]}), "elem2 in S:", [r["o"] for r in res if r["elem2"] and not r["inS"]])
# all sets (not only -1 mult) where m | gcd(v,s) fails with n square -- shows the condition has teeth
nt = [r for r in res if r["m"]*r["m"] == r["n"] and r["m"] > 1 and math.gcd(r["v"], r["s"]) % r["m"]]
print("sets with n square, m>1, m not | gcd(v,s) (no -1 multiplier possible):", len(nt), "of", sum(r["m"]*r["m"] == r["n"] for r in res))
print("any of them with -1 mult?", [r["o"] for r in nt if r["gp"]])
