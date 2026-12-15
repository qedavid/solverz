"""python summarize.py <target dir>: per rule KILL counts by status, STOP/TIMEOUT/ERR, done; hits on open rows."""
import collections
import os
import sys

T = os.path.abspath(sys.argv[1])
out = os.path.join(T, "out")
hits = collections.defaultdict(list)
for fn in sorted(os.listdir(out)):
    rule = fn[:-4]
    c = collections.Counter()
    state = "running"
    for line in open(os.path.join(out, fn), encoding="utf-8"):
        if line.startswith("#done"):
            state = "done " + line.split()[1] + "s"
        elif line.startswith("#stop"):
            state = "STOPPED"
        elif not line.startswith("#") and line.strip():
            rid, st, tag, ex = (line.rstrip("\n").split("\t") + [""])[:4]
            c[(tag, st)] += 1
            if tag == "KILL" and st == "open":
                hits[rid].append((rule, ex))
            if tag in ("STOP", "ERR") and c[(tag, st)] <= 2:
                print(f"  {rule} {tag} {rid} {ex[:100]}")
    print(f"{rule:12s} {state:12s} " + " ".join(f"{t}/{s}={n}" for (t, s), n in sorted(c.items())))
print(f"open rows hit: {len(hits)}")
for rid, L in sorted(hits.items()):
    print(rid, "; ".join(f"{r}: {e[:90]}" for r, e in L))
