"""Validation rows: SDS(G, w, 0) that EXIST on non-cyclic abelian G, |G| <= NMAX, built from
(a) CW(d,s) Yes/All on Z_d (cwm.json), (b) Z2xZ2 weight 4, (c) Menon DS (v = 4n, ds.json Yes/All) -> SDS(G', v, 0)
by +-1 recoding, (d) products of two of these (Kronecker), each embedded in G (a subgroup B <= G gives
SDS(G, w, 0) by extension by zero). Rows not already an AH exists cell are written."""
import json, re, sys, pickle, itertools, math, collections
sys.path.insert(0, "."); from fac import factorint
NMAX = int(sys.argv[1]); CW = sys.argv[2]
def inv(ms):
    byp = collections.defaultdict(list)
    for m in ms:
        for p, e in factorint(m).items(): byp[p].append(p**e)
    r = max((len(x) for x in byp.values()), default=0); out = [1]*r
    for p, qs in byp.items():
        qs.sort(reverse=True)
        for i, q in enumerate(qs): out[r-1-i] *= q
    return tuple(x for x in out if x > 1)
def groups(N):  # all abelian groups of order N as invariant factor tuples
    def parts(e, mx=None):
        if e == 0: yield (); return
        for a in range(min(e, mx or e), 0, -1):
            for rest in parts(e - a, a): yield (a,) + rest
    fs = list(factorint(N).items()); out = []
    for combo in itertools.product(*[list(parts(e)) for p, e in fs]):
        out.append(inv([p**a for (p, e), pt in zip(fs, combo) for a in pt]))
    return out
def embeds(B, G):  # B <= G iff i-th largest invariant factor of B divides i-th largest of G
    b, g = sorted(B, reverse=True), sorted(G, reverse=True)
    return len(b) <= len(g) and all(gi % bi == 0 for bi, gi in zip(b, g))
d = json.load(open(CW, encoding="utf-8")); base = set()
for k, v in d.items():
    n, s = map(int, re.findall(r"\d+", k))
    if v["status"] in ("Yes", "All") and n <= NMAX: base.add(((n,), s*s))
base.add(((2, 2), 4))
for v, k, lam, ms, st in pickle.load(open("ds_recs.pkl", "rb")):
    if st in ("Yes", "All") and v == 4*(k-lam) and v <= NMAX: base.add((inv(ms), v))
objs = set(base)
for (B1, w1), (B2, w2) in itertools.combinations_with_replacement(sorted(base), 2):
    if math.prod(B1)*math.prod(B2) <= NMAX: objs.add((inv(B1+B2), w1*w2))
ah = set()
for line in open(sys.argv[3], encoding="utf-8"):
    f = line.split("\t")
    if len(f) > 2 and f[2] == "exists": ah.add(f[1])
rows = set()
for N in range(4, NMAX+1):
    for G in groups(N):
        if len(G) < 2: continue
        for B, w in objs:
            if embeds(B, G) and w <= N:
                key = f"SDS({N},{w},0,[{','.join(map(str,G))}])"
                if key not in ah: rows.add((N, key, B, w))
with open(sys.argv[4], "w", encoding="utf-8") as f:
    f.write("id\tkey\tstatus\tsource\n")
    for N, key, B, w in sorted(rows):
        f.write(f"{key}\t{key}\texists\t{B}:{w}\n")
print(len(base), len(objs), len(rows))
