"""Instance check of Tan's Thm 3.4: for each row run both ways, per order u with both lists complete,
|theorem-free list| (every X with X X^(-1) = n) must equal |normal-form list| (the theorem says every solution is a
translate of a normal form; the normal-form list is a subset by construction, so equal sizes = equal sets)."""
import re, collections, os
def lists(info):
    m = re.search(r"lists \[([^\]]*)\]", info); out = {}
    if not m: return out
    for t in m.group(1).split():
        u = int(re.match(r"u(\d+)", t).group(1)); val = t.split(":")[1]
        if val != "cut": out[u] = int(val)
    return out
thm = {}
for fn in ("sample_ind10.tsv", "allbig_ind11.tsv", "allbig_ind12b.tsv", "retry_ind12.tsv", "allsmall_ind12.tsv", "allsmall_ind12b.tsv"):
    if os.path.exists(fn):
        for l in open(fn).read().splitlines():
            p = l.split("\t"); info = next((x for x in p if "lists [" in x), "")
            if info: thm[p[0]] = (p[2], lists(info))
rows = [l.split("\t") for fn in ("nothm_ind.tsv", "nothm_levels_ind.tsv") if os.path.exists(fn) for l in open(fn).read().splitlines() if l.strip()]
eq = ne = 0; nocmp = []
for p in rows:
    info = next((x for x in p if "lists [" in x), ""); free = lists(info)
    t = thm.get(p[0])
    if not t: nocmp.append(p[0]); continue
    common = sorted(set(free) & set(t[1]))
    pairs = [(u, free[u], t[1][u]) for u in common]
    bad = [x for x in pairs if x[1] != x[2]]
    eq += len(pairs) - len(bad); ne += len(bad)
    print(p[0], "theorem-free:", p[2], "| with theorem:", t[0], "| orders compared", [(u, a) for u, a, b in pairs], "MISMATCH " + str(bad) if bad else "")
print("orders compared", eq + ne, "equal", eq, "differ", ne, "| rows without a theorem run yet", nocmp)
