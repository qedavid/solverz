import csv, re, collections, sys, io
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8")
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
inst = {r["id"]: r for r in csv.DictReader(open(WT + "/instances.csv", encoding="utf-8", newline=""))}
def ids(n): return [l.split("\t")[0].strip() for l in open(WT + "/scratch/solutions-draft/" + n, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
objs = {}
for line in open(WT + "/objects/_objects.md", encoding="utf-8"):
    c = [x.strip() for x in line.split("|")]
    if len(c) > 6 and re.fullmatch(r"O\d+", c[1]):
        objs[c[1]] = dict(obj=c[3], inst=c[4], src=c[5], lean=c[7])
byinst = collections.defaultdict(list)
for o, d in objs.items():
    for i in re.findall(r"N\d+", d["inst"]): byinst[i].append(o)
for f in ("rows-Sets.tsv", "rows-Sets-2026-11-25.tsv"):
    L = ids(f)
    rounds = collections.Counter(); noobj = []; multi = []; onum = []
    for i in L:
        os_ = byinst.get(i, [])
        if not os_: noobj.append(i); continue
        if len(os_) > 1: multi.append((i, os_))
        o = os_[-1]; onum.append(int(o[1:]))
        m = re.match(r"round ([\w-]+)", objs[o]["src"])
        rounds[m.group(1) if m else objs[o]["src"][:40]] += 1
    print(f, len(L), dict(rounds), "| no object:", noobj, "| multi:", multi[:5], "| O range:", min(onum), max(onum))
def where(o):
    i = re.findall(r"N\d+", objs[o]["inst"])
    return [(x, inst[x]["solution"] or "untagged", inst[x]["status"]) for x in i]
B40 = set(ids("rows-Sets.tsv")); B44 = set(ids("rows-Sets-2026-11-25.tsv")); UN = set(ids("unplaced.tsv"))
def place(o):
    r = []
    for x, sol, st in where(o):
        r.append(f"{x}:{'B40' if x in B40 else 'B44' if x in B44 else 'unplaced' if x in UN else sol}")
    return ",".join(r)
groups = {"FMX": "O272 O282 O449 O454 O506 O517 O524", "HCG": "O293 O294 O504 O103", "S6": "O140 O141 O202 O203 O204 O205 O208", "blocks243": "O297 O298 O299 O300",
          "64,22,6": "O120 O121 O122 O123 O124 O125", "famS": "O505 O513 O447 O448", "upstream": "O149 O498 O511 O512 O519 O109 O110", "O236": "O236"}
for g, s in groups.items():
    print(g, "; ".join(f"{o} {objs[o]['obj'][:34]} -> {place(o)}" for o in s.split()))
# objects in O108..O524 whose instance is untagged and not in B40/B44/unplaced, or tagged other than Z50
c = collections.Counter()
for n in range(108, 525):
    o = f"O{n}"
    if o not in objs: c["missing object"] += 1; continue
    for x, sol, st in where(o):
        c["B40" if x in B40 else "B44" if x in B44 else "unplaced" if x in UN else sol] += 1
print("O108-O524 by place:", dict(c))
