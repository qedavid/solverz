"""Compare my per-class list sizes and contraction counts with the join's records (out/*.jsonl), per row."""
import json, glob, re, sys, collections
J = r"problems/signed-difference-sets/scratch/library/coverage/join/out/"
rec = {}
for f in sorted(glob.glob(J + "pass*.jsonl")):
    for line in open(f):
        try: r = json.loads(line)
        except Exception: continue
        if r.get("status") in ("none", "exists"): rec[r["id"]] = r
files = sys.argv[1:]
for fn in files:
    for line in open(fn):
        p = line.rstrip("\n").split("\t")
        rid = p[0]; info = next((x for x in p if "lists [" in x or "contractions=" in x), "")
        r = rec.get(rid)
        if r is None: print(rid, "no join record"); continue
        theirs = collections.Counter((c["u"], c["all"]) for c in r.get("channels", []) if "all" in c and not c.get("cut"))
        m = re.search(r"lists \[([^\]]*)\]", info)
        mine = collections.Counter()
        if m:
            for t in m.group(1).split():
                u, rest = t[1:].split(":")[0], t.split(":")[1]
                if rest != "cut": mine[(int(re.match(r"\d+", u).group()), int(rest))] += 1
        mc = re.search(r"contractions=(\d+)", info)
        tc = r.get("contraction", {}).get("count")
        # theirs lists only the classes computed before a stop; compare on orders both have complete
        common = {u for (u, _) in theirs} & {u for (u, _) in mine}
        t2 = {k: v for k, v in theirs.items() if k[0] in common}; m2 = {k: v for k, v in mine.items() if k[0] in common}
        same = t2 == m2
        print(rid, p[2], "| contractions mine", mc.group(1) if mc else "-", "theirs", tc, "| lists", "EQUAL" if same else "DIFFER", dict(t2) if not same else "", dict(m2) if not same else "", "orders", sorted(common))
