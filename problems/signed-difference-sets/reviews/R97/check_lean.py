"""Check 1 (Lean side): each proposal row's `lean` name is a theorem declared in a module the
library root imports, and its statement is (¬) HasSDS G k lam for the row's own key."""
import csv, glob, os, re, sys, collections, json
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
D = os.path.join(WT, "scratch", "solutions-draft")
LEAN = os.path.join(WT, "lean")
inst = {r["id"]: r for r in csv.DictReader(open(os.path.join(WT, "instances.csv"), encoding="utf-8", newline=""))}

# import graph
def mod_of(path):
    rel = os.path.relpath(path, LEAN).replace("\\", "/")
    return rel[:-5].replace("/", ".")
files = [p for p in glob.glob(os.path.join(LEAN, "**", "*.lean"), recursive=True) if ".lake" not in p.replace("\\", "/").split("/")]
mods = {mod_of(p): p for p in files}
imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)")
imports = {}
for m, p in mods.items():
    L = []
    with open(p, encoding="utf-8") as f:
        for line in f:
            mm = imp_re.match(line)
            if mm:
                L.append(mm.group(1))
    imports[m] = L
reach = set(); stack = ["SignedDifferenceSets"]
while stack:
    m = stack.pop()
    if m in reach or m not in mods: continue
    reach.add(m); stack.extend(imports[m])
print("modules:", len(mods), "reachable from root:", len(reach))

# declarations
decl = {}
ns_re = re.compile(r"^\s*namespace\s+([\w.]+)")
end_re = re.compile(r"^\s*end\s+([\w.]+)\s*$")
thm_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+|protected\s+)*(?:theorem|lemma)\s+([\w.'!?]+)")
for m, p in mods.items():
    ns = []
    with open(p, encoding="utf-8") as f:
        lines = f.readlines()
    for idx, line in enumerate(lines):
        a = ns_re.match(line)
        if a: ns.append(a.group(1)); continue
        b = end_re.match(line)
        if b and ns and ns[-1] == b.group(1): ns.pop(); continue
        t = thm_re.match(line)
        if t:
            full = ".".join(ns + [t.group(1)])
            stmt = "".join(lines[idx: idx + 6])
            stmt = stmt.split(":=")[0]
            has_sorry = False
            decl.setdefault(full, []).append((m, idx + 1, " ".join(stmt.split())))
print("theorems:", len(decl))

def group_str(inv):
    return " × ".join(f"ZMod {a}" for a in inv)
key_re = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
out = []
problems = collections.defaultdict(list)
forms = collections.Counter()
for p in sorted(glob.glob(os.path.join(D, "rows-*.tsv"))):
    n = os.path.basename(p)
    if n.startswith("rows-Z"): continue
    ids = [l.split("\t")[0].strip() for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
    modcount = collections.Counter()
    for i in ids:
        r = inst[i]; name = r["lean"].strip()
        ds = decl.get(name)
        if not ds:
            problems[n].append((i, "NO DECL", name)); continue
        if len(ds) > 1:
            problems[n].append((i, "MULTI DECL", name, [d[0] for d in ds]))
        m, ln, stmt = ds[0]
        modcount[m] += 1
        if m not in reach:
            problems[n].append((i, "NOT IMPORTED", m))
        v, k, lam, inv = key_re.match(r["key"]).groups()
        inv = inv.split(",")
        st2 = re.sub(r"^theorem\s+\S+\s*", "", stmt)
        binder = None
        mb = re.match(r"\(inst : Fintype \(Grp \[([\d, ]+)\]\)\)\s*", st2)
        if mb:
            binder = mb.group(1); st2 = st2[mb.end():]
        if not st2.startswith(":"):
            problems[n].append((i, "UNPARSED", stmt[:160])); continue
        body = st2[1:].strip()
        neg = body.startswith("\u00ac")
        b2 = body.lstrip("\u00ac ").strip()
        b2 = re.sub(r"\((-?\d+)\s*:\s*\u2124\)", r"\1", b2)
        mm = re.match(r"HasSDS\s+\((.*)\)\s+(\d+)\s+(\(?-?\d+\)?)$", b2)
        m2 = re.match(r"@HasSDS\s+\(Grp \[([\d, ]+)\]\)\s+_\s+inst\s+(\d+)\s+(\(?-?\d+\)?)$", b2)
        if m2 and binder == m2.group(1):
            G = " \u00d7 ".join("ZMod " + x.strip() for x in m2.group(1).split(",")); kk = m2.group(2); ll = m2.group(3).strip("()")
            forms["Grp"] += 1
        elif mm and binder is None:
            G, kk, ll = mm.group(1), mm.group(2), mm.group(3).strip("()")
        else:
            problems[n].append((i, "UNPARSED", stmt[:160])); continue
        Gn = " ".join(G.replace("(", " ").replace(")", " ").split())
        exp = group_str(inv)
        ok = (Gn == exp) and kk == k and ll == lam and (neg == (r["status"] == "none"))
        forms[(G == exp)] += 1
        if not ok:
            problems[n].append((i, "STATEMENT MISMATCH", r["key"], r["status"], stmt[:160]))
    tops = collections.Counter(".".join(m.split(".")[1:2]) for m in modcount.elements())
    parts = collections.defaultdict(set)
    for m in modcount: parts[m.split(".")[1]].add(".".join(m.split(".")[2:]))
    out.append((n, len(ids), {k: (tops[k], len(v), sorted(v)[:3], sorted(v)[-1]) for k, v in parts.items()}))
for o in out: print(o)
print("forms:", forms)
print("PROBLEMS:")
for n, L in problems.items():
    print(n, len(L))
    for x in L[:12]: print("   ", x)
json.dump({o[0]: {k: [v[0], v[1]] for k, v in o[2].items()} for o in out}, open(os.path.join(WT, "scratch/refuter/solutions-review/modules.json"), "w"), indent=1)
