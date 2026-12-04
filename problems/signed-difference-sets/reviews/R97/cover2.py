"""Item 4: rows of each proposal named by the reviews its Refuter cell cites (review text; text + review folder)."""
import csv, os, pickle, collections
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
hits = pickle.load(open(WT + "/scratch/refuter/solutions-review/cover.pkl", "rb"))
def ids(n): return [l.split("\t")[0].strip() for l in open(WT + "/scratch/solutions-draft/" + n, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
P = [("B1","rows-A7-C10-C16.tsv","R27 R26 R13"),("B2","rows-JoinCoset-C10.tsv","R53 R5 R26"),("B3","rows-A4-C10-C16.tsv","R54 R13"),("B4","rows-C47.tsv","R52"),
("B5","rows-C50-C87.tsv","R59 R86"),("B6","rows-C51-C52.tsv","R54"),("B7","rows-C53-C82.tsv","R56 R53"),("B8","rows-C54.tsv","R60"),("B9","rows-C55-C62.tsv","R57"),
("B10","rows-C56.tsv","R65"),("B11","rows-C57-C61.tsv","R64 R62"),("B12","rows-C58.tsv","R68 R61"),("B13","rows-C59.tsv","R66"),("B14","rows-C60.tsv","R66"),
("B15","rows-C63.tsv","R63"),("B16","rows-C64.tsv","R72"),("B17","rows-C65.tsv","R74"),("B18","rows-C66-C81.tsv","R75 R83"),("B19","rows-C67-C78.tsv","R73 R81"),
("B20","rows-C68.tsv","R76"),("B21","rows-Ext-C34-C36-C38.tsv","R42 R43 R46 R70"),("B22","rows-Ext-C41-C43.tsv","R47 R49 R50"),("B23","rows-C69-C71-C73.tsv","R77"),
("B24","rows-C70.tsv","R79"),("B25","rows-C72-C76.tsv","R78"),("B26","rows-C74.tsv","R80"),("B27","rows-C75.tsv","R82"),("B28","rows-C79-C83-C86.tsv","R82 R84 R86"),
("B29","rows-C80.tsv","R83"),("B30","rows-C84.tsv","R84"),("B31","rows-C85.tsv","R85 R89"),("B32","rows-C88.tsv","R86"),("B33","rows-C89-C90.tsv","R87"),
("B34","rows-C91.tsv","R88"),("B35","rows-C92.tsv","R89"),("B36","rows-C93.tsv","R89"),("B37","rows-C94.tsv","R90"),("B38","rows-C96-C97.tsv","R92"),
("B39","rows-C98.tsv","R91"),("B40","rows-Sets.tsv","R53 R54"),("B41","rows-C99.tsv","R93 R94"),("B42","rows-C100.tsv","R94"),("B43","rows-C101.tsv","R91"),
("B44","rows-Sets-2026-11-25.tsv","R53")]
inst = {r["id"]: r for r in csv.DictReader(open(WT + "/instances.csv", encoding="utf-8", newline=""))}
for b, f, rs in P:
    L = ids(f); S = set(L)
    md = set(); alls = set()
    for r in rs.split():
        md |= hits[r]["md"] & S; alls |= (hits[r]["md"] | hits[r]["dir"]) & S
    per = " ".join(f"{r}:{len(hits[r]['md'] & S)}/{len((hits[r]['md']|hits[r]['dir']) & S)}" for r in rs.split())
    miss = [i for i in L if i not in alls]
    mods = collections.Counter(inst[i]["lean"].split(".")[1] for i in miss)
    print(f"{b} {len(L)} rows | in text {len(md)}, text+folder {len(alls)} | {per} | not named: {dict(mods)} {miss[:8]}")
