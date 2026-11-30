"""Compare the Rust hit lists (out/<t>.tsv) with the old scripts' (stage2/<t>/out/*.tsv): per rule and per case.
Usage: [VMAX=v] python compare.py <t> [old dirs...]; writes out/<t>_compare.tsv (key, in_old, in_new, old rules, new rules)."""
import collections, glob, os, sys

S2 = os.path.join(os.path.dirname(__file__), "..", "E20")  # E21 copy: was scratch/crosstables2/stage2
OUT = os.path.join(os.path.dirname(__file__), os.environ.get("OUTDIR", "out"))


def old_hits(dirs):
    h = collections.defaultdict(set)  # key -> rules
    scanned = collections.defaultdict(set)  # rule -> keys with a verdict line (any)
    for d in dirs:
        for f in glob.glob(os.path.join(S2, d, "out", "*.tsv")):
            r = os.path.basename(f)[:-4]
            for line in open(f, encoding="utf-8"):
                if line.startswith("#"):
                    continue
                p = line.rstrip("\n").split("\t")
                if len(p) >= 3:
                    scanned[r].add(p[0])
                    if p[1] == "open" and p[2] == "KILL":
                        h[p[0]].add(r)
    return h, scanned


def new_hits(t):
    h = collections.defaultdict(dict)
    status = {}
    for line in open(os.path.join(OUT, f"{t}.tsv"), encoding="utf-8").readlines()[1:]:
        key, st, rule, w = line.rstrip("\n").split("\t")
        status[key] = st
        if st == "open":
            h[key][rule] = w
    return h, status


def main():
    t = sys.argv[1]
    vmax = int(os.environ.get("VMAX", "0"))
    dirs = sys.argv[2:] or [t]
    old, scanned = old_hits(dirs)
    new, _ = new_hits(t)
    if vmax:  # the old scan covered v <= vmax only
        v_of = lambda k: int(k[k.index("(") + 1:].split(",")[0])
        new = {k: r for k, r in new.items() if v_of(k) <= vmax}
    rules = sorted(set(r for rs in old.values() for r in rs) | set(r for rs in new.values() for r in rs))
    print(f"== {t}: old {len(old)} open hits, new {len(new)}; both {len(set(old) & set(new))}, "
          f"old only {len(set(old) - set(new))}, new only {len(set(new) - set(old))}")
    print(f"{'rule':10} {'old':>6} {'new':>6} {'both':>6} {'old-only':>8} {'new-only':>8}")
    for r in rules:
        o = {k for k, rs in old.items() if r in rs}
        n = {k for k, rs in new.items() if r in rs}
        print(f"{r:10} {len(o):6} {len(n):6} {len(o & n):6} {len(o - n):8} {len(n - o):8}")
    with open(os.path.join(OUT, f"{t}_compare.tsv"), "w", encoding="utf-8") as f:
        f.write("key\tin_old\tin_new\told_rules\tnew_rules\n")
        for k in sorted(set(old) | set(new)):
            f.write(f"{k}\t{int(k in old)}\t{int(k in new)}\t{','.join(sorted(old.get(k, ())))}\t"
                    f"{'; '.join(f'{r}: {w}' for r, w in sorted(new.get(k, {}).items()))}\n")


if __name__ == "__main__":
    main()
