"""Collect KILL lines on open rows of a target: rid -> [(rule, excerpt)]. Also tags per status."""
import collections, os, sys
def hits(target):
    out = os.path.join(target, "out"); H = collections.defaultdict(list); tags = collections.Counter()
    for fn in sorted(os.listdir(out)):
        rule = fn[:-4]
        for line in open(os.path.join(out, fn), encoding="utf-8"):
            if line.startswith("#") or not line.strip(): continue
            rid, st, tag, ex = (line.rstrip("\n").split("\t") + [""])[:4]
            tags[(rule, tag, st)] += 1
            if tag == "KILL" and st == "open": H[rid].append((rule, ex))
    return H, tags
if __name__ == "__main__":
    H, T = hits(sys.argv[1]); print(len(H))
