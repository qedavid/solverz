"""E34: the 47 float-enumerated E cases (papers/P2/data/open/e-audit.tsv) and the list sizes their deciding run recorded.

python refs.py <main-folder scratch dir>  -> cases.tsv: id, key, source (structure | join), U, V, the record's contraction
count and per order u its list size ('all'), the record's status and reason, the record file.

Sources (main folder, git-ignored scratch): the structure round's runs `ideator/2026-11-15-structure/eng/*.jsonl`
(lists.py: join.py's builders with spec4's spectral fallback) and the join's runs `library/coverage/join/out/*.jsonl`.
Per case the record with status `none` is taken; for a structure case the one whose lists were all complete.
"""
import csv
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = r"F:WIN_DATADocumentsCodingsolverz.worktreessigned-difference-setsproblemssigned-difference-sets"
AUDIT = os.path.join(PROB, "papers", "P2", "data", "open", "e-audit.tsv")


def cases():
    out = []
    for r in csv.DictReader(open(AUDIT, encoding="utf-8"), delimiter="\t"):
        why = r["why"]
        if r["old"] == "E" and r["new"] == "N" and ("structure:" in why or why.startswith("join:")):
            src = "structure" if "structure:" in why else "join"
            out.append((r["id"], r["key"], src, why))
    return out


def records(pattern):
    rec = {}
    for f in sorted(glob.glob(pattern)):
        for line in open(f, encoding="utf-8"):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if "id" in r:
                rec.setdefault(r["id"], []).append((os.path.basename(f), r))
    return rec


def sizes_structure(r):
    """per order u: the list size (lists.py records ch = [[u, size], ...]: one per class)."""
    out = {}
    for u, s in r.get("ch", []):
        out.setdefault(str(u), set()).add(s)
    return {u: (min(s) if len(s) == 1 else sorted(s)) for u, s in out.items()}, (r.get("contr") or [None, None])[1]


def sizes_join(r):
    out = {}
    for c in r.get("channels", []):
        if "all" in c and not c.get("cut"):
            out.setdefault(str(c["u"]), set()).add(c["all"])
    return {u: (min(s) if len(s) == 1 else sorted(s)) for u, s in out.items()}, r.get("contraction", {}).get("count")


def main():
    scratch = sys.argv[1]
    st = records(os.path.join(scratch, "ideator", "2026-11-15-structure", "eng", "*.jsonl"))
    jo = records(os.path.join(scratch, "library", "coverage", "join", "out", "*.jsonl"))
    lines = ["id\tkey\tsource\tU\tV\tcontr\tlists\tstatus\treason\trecord"]
    for rid, key, src, why in cases():
        pool = st if src == "structure" else jo
        cand = [(f, r) for f, r in pool.get(rid, []) if r.get("status") == "none"]
        if not cand:
            lines.append(f"{rid}\t{key}\t{src}\t-\t-\t-\t-\tno none record\t-\t-")
            continue
        f, r = cand[-1]
        if src == "structure":
            # prefer a record with every class list complete and recorded
            full = [(f2, r2) for f2, r2 in cand if r2.get("ch") and all(isinstance(s, int) for _, s in r2["ch"])]
            f, r = (full or cand)[-1]
            sz, co = sizes_structure(r)
        else:
            sz, co = sizes_join(r)
        lines.append(f"{rid}\t{key}\t{src}\t{r.get('U')}\t{r.get('V')}\t{co}\t{json.dumps(sz)}\t{r.get('status')}\t"
                     f"{r.get('reason')}\t{f}")
    open(os.path.join(HERE, "cases.tsv"), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
