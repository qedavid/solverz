"""Recompute newResultsExclusive (F13) from the reach-scan matrix files: kills on `none` cases per curated criterion,
unique = kills minus every other curated criterion's kills; also which unique cases meet another test's timeouts."""
import ast, glob, os, re, subprocess, sys, collections
RS = "papers/P2/data/reach-scan/"
src = open("papers/P2/data/curate_reach.py", encoding="utf-8").read()
LABEL = ast.literal_eval(re.search(r"LABEL = (\{.*?\n\})", src, re.S).group(1).split("#")[0] if False else re.search(r"LABEL = (\{.*?\n\})", src, re.S).group(1))
asrc = open(RS + "analyze.py", encoding="utf-8").read()
CRIT = ast.literal_eval(re.search(r"CRITERIA = (\[.*?\n\])", asrc, re.S).group(1))
rules = {c[0]: c[3] for c in CRIT}
def load(rule):
    p = RS + f"matrix/{rule}.tsv"
    paths = [p] if os.path.exists(p) else sorted(glob.glob(RS + f"matrix/{rule}.s*of*.tsv"))
    kills, to = set(), set()
    for q in paths:
        for ln in open(q, encoding="utf-8"):
            f = ln.rstrip("\n").split("\t")
            if len(f) >= 3 and f[2] == "KILL" and f[1] == "none": kills.add(f[0])
            elif len(f) >= 3 and f[2] == "TIMEOUT": to.add(f[0])
    return kills, to
K, T = {}, {}
for crit in LABEL:
    ks, ts = zip(*[load(r) for r in rules[crit]])
    K[crit], T[crit] = set().union(*ks), set().union(*ts)
tot = 0
for crit, (lab, name, _) in LABEL.items():
    if lab in ("thm:sylow", "thm:cube", "thm:unram"):
        others = set().union(*[k for c, k in K.items() if c != crit])
        u = K[crit] - others
        tout = set().union(*[t for c, t in T.items() if c != crit])
        print(lab, "reach", len(K[crit]), "unique", len(u), "unique cases meeting another test's timeout", len(u & tout))
        tot += len(u)
        if lab == "thm:sylow": open("scratch/audit/R160/sylow_unique.txt", "w").write("\n".join(sorted(u)))
        if lab == "thm:cube": open("scratch/audit/R160/cube_unique.txt", "w").write("\n".join(sorted(u)))
print("total", tot)
base = subprocess.run(["git", "show", "signed-difference-sets/p2-baseline-8:./papers/P2/data/reach.tsv"], capture_output=True, text=True).stdout
print([l for l in base.splitlines() if re.match(r"thm:(sylow|cube|unram)\t", l)])
