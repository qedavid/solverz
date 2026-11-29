"""Independent fold keys: G = Z2 x H iff some invariant factor has 2-adic valuation 1; H by elementary divisors."""
import pickle, sys, collections
sys.path.insert(0, "."); from fac import factorint
recs = pickle.load(open("ds_recs.pkl", "rb"))
def inv_from_elem(el):  # el: list of prime powers -> invariant factors ascending
    byp = collections.defaultdict(list)
    for q in el:
        p = min(factorint(q)); byp[p].append(q)
    r = max(len(x) for x in byp.values()) if byp else 0; inv = [1]*r
    for p, qs in byp.items():
        qs.sort(reverse=True)
        for i, q in enumerate(qs): inv[r-1-i] *= q
    return [x for x in inv if x > 1] or [1]
want = collections.defaultdict(list); stat = {}
for v, k, lam, ms, s in recs:
    if s not in ("Yes", "All", "Open"): continue
    el = []
    for m in ms: el += [p**e for p, e in factorint(m).items()]
    if 2 not in el: continue
    el.remove(2)
    H = inv_from_elem(el)
    key = f"SDS({v//2},{k-lam},0,[{','.join(map(str,H))}])"
    want[key].append((v, k, lam, ms, s))
    stat[key] = "exists" if (s != "Open" or stat.get(key) == "exists") else "open"
got = {}
for line in open(sys.argv[1] + "/rows.tsv", encoding="utf-8"):
    if line.startswith("id\t"): continue
    rid, key, st = line.rstrip("\n").split("\t"); got[key] = st
print("keys", len(got), "expected", len(want), "status diffs", sum(1 for q in got if stat.get(q) != got[q]), "missing", len(set(want) - set(got)), "extra", len(set(got) - set(want)))
print(collections.Counter(stat.values()))
multi = collections.Counter(len(v) for v in want.values()); print("DS entries per key:", multi)
mixed = [q for q, L in want.items() if len({x[1] for x in L}) > 1][:5]; print("keys from different (v,k,lam):", len([q for q, L in want.items() if len({(x[0],x[1],x[2]) for x in L}) > 1]), mixed)
pickle.dump((dict(want), stat), open("fold_want.pkl", "wb"))
