"""instances.csv in every commit a push made public (not only the tip): any answer stated earlier than fp.py found?"""
import csv, sys, io, json, re
sys.path.insert(0, ".")
import leanidx as L
rel = {(r["gordon_key"]): r["answer"] for r in csv.DictReader(open(sys.argv[1], encoding="utf-8")) if r["gordon_key"]}
found = json.load(open("fp-out.json"))["found"]
pushes = []
for b in ("origin/main", "origin/solve/signed-difference-sets"):
    for ln in L.git("reflog", "show", "--date=iso", "--format=%H|%gd|%gs", f"refs/remotes/{b}").splitlines():
        h, sel, msg = ln.split("|")
        if msg == "update by push":
            pushes.append((re.search(r"@\{(.+?)\}", sel).group(1), h))
pushes.sort()
earliest, prev = {}, []
for when, h in pushes:
    cs = L.git("rev-list", h, "--not", *prev, "--", f"{L.PROB}/instances.csv").split() if prev else \
         L.git("rev-list", h, "--", f"{L.PROB}/instances.csv").split()
    for c in cs:
        tab = L.git("show", f"{c}:{L.PROB}/instances.csv")
        if not tab.startswith("id,"): continue
        for x in csv.DictReader(io.StringIO(tab)):
            k = x["key"]
            if k in rel and x["status"] == rel[k] and (k not in earliest or when[:10] < earliest[k][0]):
                earliest[k] = (when[:10], c[:8])
    prev.append(h)
    print(when[:16], h[:8], len(cs), "commits touching instances.csv", flush=True)
diff = [(k, v, found[k][0]) for k, v in earliest.items() if v[0] < found[k][0]]
print(len(diff), "rows stated in a pushed non-tip commit before the tip-based date:", diff[:10])
