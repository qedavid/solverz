"""Compare Lemma S verdicts per (t, m, H) of lemma_s_own output with scratch/lander/round2/subds-all-3-12.out."""
import re, sys
theirs = {}
for L in open(sys.argv[1], encoding="utf-8"):
    mt = re.match(r"\s+t=(\d+) m=(\d+) .*? H=(.*?) F=ord_e\(2\)=(\d+): .*LemmaS: (DEAD|pass)", L)
    if mt:
        g = "x".join(map(str, sorted(int(x) for x in mt.group(3).replace("Z", "").split(" x "))))
        theirs[(int(mt.group(1)), int(mt.group(2)), g)] = (int(mt.group(4)), mt.group(5), L.strip()[:260])
mine = {}
for L in open(sys.argv[2], encoding="utf-8"):
    mt = re.match(r"t=(\d+) m=(\d+) v=\d+ H=(\S+) F=(\d+): (.*)", L)
    mine[(int(mt.group(1)), int(mt.group(2)), mt.group(3))] = (int(mt.group(4)), mt.group(5))
print("groups: theirs", len(theirs), "mine", len(mine), "same keys:", set(theirs) == set(mine))
nS = nSp = 0
for key in sorted(mine):
    Ft, vt, Lt = theirs[key]; Fm, vm = mine[key]
    myS = vm.startswith("S ")
    if vm.startswith("S'"): nSp += 1
    if myS: nS += 1
    if Ft != Fm or (vt == "DEAD") != myS:
        print("DIFF", key, "| theirs:", Lt, "| mine:", Fm, vm)
print("my Lemma S kills:", nS, " my S' kills (Lemma S passed):", nSp)
