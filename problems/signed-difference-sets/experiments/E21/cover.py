import sys, glob, os, collections
S2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "E20")  # E21 copy: was ../crosstables2/stage2
def hits(ts):
    h = collections.defaultdict(set)
    for t in ts:
        for f in glob.glob(f"{S2}/{t}/out/*.tsv"):
            r = os.path.basename(f)[:-4]
            for line in open(f, encoding="utf-8"):
                if line.startswith("#"): continue
                p = line.rstrip("\n").split("\t")
                if len(p) >= 3 and p[1] == "open" and p[2] == "KILL":
                    h[r].add(p[0])
    return h
for name, ts in [("t1", ["t1"]), ("t2", ["t2"]), ("t4", ["t4", "t4h"]), ("t5", ["t5"])]:
    h = hits(ts)
    allh = set().union(*h.values()) if h else set()
    print("==", name, len(allh))
    cov = set(); left = dict(h)
    while left:
        r = max(left, key=lambda r: len(left[r] - cov))
        g = len(left[r] - cov)
        if g == 0: break
        cov |= left[r]; del left[r]
        print(f"  {r:12s} +{g:5d} cum {len(cov):5d} {100*len(cov)/len(allh):.1f}%  (total {len(h[r])})")
