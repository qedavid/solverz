"""Checks 1, 2, 6: rows of each proposal file against instances.csv and Gordon's diff."""
import csv, glob, os, re, sys, collections

WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
DRAFT = os.path.join(WT, "scratch", "solutions-draft")

inst = {}
with open(os.path.join(WT, "instances.csv"), newline="", encoding="utf-8") as f:
    for r in csv.DictReader(f):
        assert r["id"] not in inst
        inst[r["id"]] = r

diff = {}
with open(os.path.join(WT, "scratch", "gordon-diff-0363d5b.tsv"), newline="", encoding="utf-8") as f:
    for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
        diff[r["id"]] = r

def read_ids(path):
    ids = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\r\n")
            if not line.strip():
                continue
            first = line.split("\t")[0].strip()
            if first == "id":
                continue
            ids.append(first)
    return ids

files = sorted(glob.glob(os.path.join(DRAFT, "rows-*.tsv")))
bfiles = [p for p in files if not os.path.basename(p).startswith("rows-Z")]
zfiles = [p for p in files if os.path.basename(p).startswith("rows-Z")]

where = collections.defaultdict(list)
rows = {}
for p in bfiles:
    ids = read_ids(p)
    rows[os.path.basename(p)] = ids
    if len(ids) != len(set(ids)):
        print("DUP in", p, [i for i, c in collections.Counter(ids).items() if c > 1])
    for i in ids:
        where[i].append(os.path.basename(p))
unplaced = read_ids(os.path.join(DRAFT, "unplaced.tsv"))
for i in unplaced:
    where[i].append("unplaced.tsv")

untagged = [i for i, r in inst.items() if r["status"] in ("none", "exists") and r["lean"].strip() and not r["solution"].strip()]
print("untagged settled rows:", len(untagged))
print("status values:", collections.Counter(r["status"] for r in inst.values()))
print("source values (untagged):", collections.Counter(inst[i]["source"] for i in untagged))

# check 2
missing = [i for i in untagged if i not in where]
multi = {i: w for i, w in where.items() if len(w) > 1}
extra = [i for i in where if i not in untagged]
print("check2: missing from every file:", missing)
print("check2: in more than one file:", multi)
print("check2: listed but not untagged-settled:", [(i, where[i], inst.get(i, {}).get("status"), inst.get(i, {}).get("solution")) for i in extra])

# check 1 + 6
tot = 0
for name, ids in rows.items():
    tot += len(ids)
    st = collections.Counter(inst[i]["status"] for i in ids)
    src = collections.Counter(inst[i]["source"] for i in ids)
    tagged = [i for i in ids if inst[i]["solution"].strip()]
    nolean = [i for i in ids if not inst[i]["lean"].strip()]
    mods = collections.Counter(".".join(inst[i]["lean"].split(".")[1:-1]) for i in ids)
    changed = [(i, diff[i]["old"], diff[i]["new"], diff[i]["new_comment"]) for i in ids if i in diff and diff[i]["old"] != diff[i]["new"]]
    notindiff = [i for i in ids if i not in diff]
    print(f"\n{name}: {len(ids)} rows; status {dict(st)}; source {dict(src)}")
    print("   lean prefixes:", dict(mods))
    if tagged: print("   TAGGED:", tagged)
    if nolean: print("   NO LEAN:", nolean)
    if changed: print("   CHANGED UPSTREAM:", changed)
    if notindiff: print("   not in diff file:", len(notindiff), notindiff[:5])
print("\ntotal proposal rows:", tot, "unplaced:", len(unplaced), "sum:", tot + len(unplaced))

# Z files vs solution column
for p in zfiles:
    z = os.path.basename(p)[5:-4]
    ids = set(read_ids(p))
    col = {i for i, r in inst.items() if r["solution"].strip() == z}
    if ids != col:
        print("Z MISMATCH", z, len(ids), len(col), sorted(ids ^ col)[:10])
print("solution tags:", sorted(collections.Counter(r["solution"] for r in inst.values() if r["solution"].strip()).items(), key=lambda t: int(re.sub(r"\D", "", t[0]) or 0)))
# unplaced
print("\nunplaced:")
for i in unplaced:
    r = inst[i]; d = diff.get(i)
    print("  ", i, r["key"], r["source"], r["status"], r["lean"], "| diff:", (d["old"], d["new"], d["new_comment"]) if d else None)
