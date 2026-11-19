"""Markdown for Finding 4 (theorem-free decisions and the instance check of Thm 3.4)."""
import math, re, subprocess
R = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
J = {l.split("\t")[0]: l.split("\t") for l in open(R).read().splitlines()[1:]}
rows = {}
for fn in ("nothm_ind.tsv", "nothm_levels_ind.tsv"):
    try:
        for l in open(fn).read().splitlines():
            p = l.split("\t")
            if p[0] not in rows or p[2] in ("none", "exists"): rows[p[0]] = p
    except FileNotFoundError: pass
none = [r for r in rows.values() if r[2] == "none"]
und = [r for r in rows.values() if r[2] not in ("none", "exists")]
ex = [r for r in rows.values() if r[2] == "exists"]
def nU(rid): return math.prod(int(x) for x in J[rid][3].split("x"))
print(f"rows tried {len(rows)}; none {len(none)}; exists {len(ex)}; undecided {len(und)}")
print("none rows: " + ", ".join(f"{r[0]} {r[1][3:].split(',[')[0]}) on {J[r[0]][3]} x Z{J[r[0]][4]}" for r in sorted(none, key=lambda r: int(r[0][1:]))))
print("by |U|:", sorted({nU(r[0]) for r in none}))
print("undecided: " + ", ".join(f"{r[0]} ({r[3]})" for r in und))
print(subprocess.run(["python", "thm_check.py"], capture_output=True, text=True).stdout.strip().splitlines()[-1])
