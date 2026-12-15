"""Item 4: how many of a proposal's rows does each review (R<n>.md + files under R<n>/) mention, by id or by key/parameters."""
import csv, glob, os, re, collections, sys, pickle
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
inst = {r["id"]: r for r in csv.DictReader(open(WT + "/instances.csv", encoding="utf-8", newline=""))}
key_re = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
rows = {}
for p in sorted(glob.glob(WT + "/scratch/solutions-draft/rows-*.tsv")):
    n = os.path.basename(p)
    if n.startswith("rows-Z"): continue
    rows[n] = [l.split("\t")[0].strip() for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
allids = set(i for L in rows.values() for i in L)
cache = WT + "/scratch/refuter/solutions-review/cover.pkl"
if os.path.exists(cache):
    hits = pickle.load(open(cache, "rb"))
else:
    hits = {}  # review -> {"md": set(ids), "dir": set(ids)}
    idre = re.compile(r"\bN(\d+)\b"); id2 = re.compile(r"\bn(\d+)\b")
    keyidx = {}
    for i in allids:
        v, k, lam, inv = key_re.match(inst[i]["key"]).groups()
        keyidx.setdefault((v, k, lam), []).append((i, inv))
    par_re = re.compile(r"(\d+)\s*,\s*(\d+)\s*,\s*(-?\d+)(?:\s*,\s*\[([\d,\s]+)\])?")
    def scan(text):
        s = set("N" + m for m in idre.findall(text)) & allids
        s |= set("N" + m for m in id2.findall(text)) & allids
        for m in par_re.finditer(text):
            c = keyidx.get((m.group(1), m.group(2), m.group(3)))
            if c:
                inv = m.group(4).replace(" ", "") if m.group(4) else None
                for i, iv in c:
                    if inv is None and len(c) == 1: s.add(i)
                    elif inv == iv: s.add(i)
        return s
    for md in glob.glob(WT + "/reviews/R*.md"):
        r = os.path.basename(md)[:-3]
        h = {"md": scan(open(md, encoding="utf-8", errors="replace").read()), "dir": set()}
        d = WT + "/reviews/" + r
        if os.path.isdir(d):
            for f in glob.glob(d + "/**/*", recursive=True):
                if os.path.isfile(f) and os.path.getsize(f) < 30_000_000 and not f.endswith((".exe", ".pdb", ".bin", ".npz", ".pkl", ".png", ".pdf")):
                    try: h["dir"] |= scan(open(f, encoding="utf-8", errors="replace").read())
                    except Exception as e: pass
        hits[r] = h
    pickle.dump(hits, open(cache, "wb"))
for n, ids in rows.items():
    S = set(ids)
    sc = sorted(((len(S & h["md"]), len(S & (h["md"] | h["dir"])), r) for r, h in hits.items()), key=lambda t: (-t[1], -t[0]))
    top = [f"{r}: md {a}, md+dir {b}" for a, b, r in sc if b > 0][:6]
    print(f"{n} ({len(ids)}): " + "; ".join(top))
