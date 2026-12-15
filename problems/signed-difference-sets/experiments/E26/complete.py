"""E26 completion (night of 2026-12-01): the rules the scan stopped early (RuleT, RuleT79, C91S, C26halfOrb) and Q2
(C91Q2, never scanned) on the `none` cases that exactly one criterion excludes in the matrix.

python complete.py plan <queue dir>   writes <queue dir>/1_e26.tsv for pool.py (out: complete/runs.tsv)
python complete.py summary            complete/summary.tsv (per case: its criterion, the second criteria found, the
                                      undecided runs) and complete/summary.out (counts)

Criteria as in E27 (examples.CRIT: C22/C22two, C72/C72two, C91L0/C91S/C91Q2, RuleT/RuleT79, C26half/C26halfOrb one
criterion each; every other rule file one criterion). A case's verdict for a rule is unknown when the case lies beyond
the rule's scanned prefix, the rule timed out or hit its node cap there, or the rule is C91Q2. Per case only the
unknown rules of the other criteria run, cheap rules first; a run is skipped once another criterion kills the case
(the question is only whether a second criterion exists). Each run: 60 s and 4 GB (pool.py), else "capped".
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "E27"))
import examples as ex  # noqa: E402

OUT = os.path.join(HERE, "complete")
RUNS = os.path.join(OUT, "runs.tsv")
CHEAP = ("RuleT", "RuleT79", "C26halfOrb")
HEAVY = ("C91S", "C91Q2")
CAP_S, CAP_MB, KEEP_MB = 60, 4096, 4096  # keep 4 GB free beyond the cap (6 GB while the user was at the PC)
CHEAP_MB, C91S_MB, Q2_MB = 1024, 2048, 2048  # RAM caps: cheap rules (cost sample 16 MB), C91S (554 MB), Q2 (1.7 GB; under 0.5 GB in 60 s on E28)
Q2_LAG = 40  # Q2 of a case is queued this many cases after its C91S, so C91S's verdict is usually known first


def state():
    """id -> (own criterion, {rule: K/-/?}) for the none cases exactly one criterion kills in the matrix."""
    import registry
    rows = [r for r in ex.table() if r["status"] == "none"]
    M = ex.matrix()
    V = ex.verdicts(rows, M, ex.scan_ids())
    out = {}
    for r in rows:
        vd = V[r["id"]]
        crits = {ex.crit(x) for x, y in vd.items() if y == ex.KILL}
        if len(crits) == 1:
            out[r["id"]] = (r["key"], crits.pop(), {x: vd[x] for x in registry.FN})
    return out


def plan(qdir):
    S = state()
    order = sorted(S, key=lambda i: ex.size({"key": S[i][0], "id": i}))
    rules = CHEAP + HEAVY
    cheap, heavy = [], []
    for rid in order:
        key, own, vd = S[rid]
        todo = [x for x in rules if ex.crit(x) != own and vd[x] == ex.UNKNOWN]
        skip = ",".join(x for x in rules if ex.crit(x) != own) or "-"
        cheap += [(x, rid, key, skip) for x in todo if x in CHEAP]
        heavy.append([(x, rid, key, skip) for x in todo if x in HEAVY])
    seq = []
    c91s = [h[0] for h in heavy if h and h[0][0] == "C91S"]
    q2 = [t for h in heavy for t in h if t[0] == "C91Q2"]
    # interleave: C91S of case i, Q2 of the case Q2_LAG places earlier
    i = j = 0
    pos = {t[1]: n for n, t in enumerate(c91s)}
    while i < len(c91s) or j < len(q2):
        if i < len(c91s):
            seq.append(c91s[i])
            i += 1
        while j < len(q2) and pos.get(q2[j][1], -1) <= i - Q2_LAG:
            seq.append(q2[j])
            j += 1
        if i >= len(c91s):
            seq += q2[j:]
            j = len(q2)
    os.makedirs(qdir, exist_ok=True)
    # one task file per RAM class (same out file and skip rule): a run starts with its cap + 6 GB available
    for name, cap_mb, ts in (("1a_e26cheap", CHEAP_MB, cheap), ("1b_e26c91s", C91S_MB, [t for t in seq if t[0] == "C91S"]),
                             ("1c_e26q2", Q2_MB, [t for t in seq if t[0] == "C91Q2"])):
        head = (f"#out={os.path.relpath(RUNS, ex.PROB)} cap_s={CAP_S} cap_mb={cap_mb} free_mb={cap_mb + KEEP_MB} "
                f"max_workers=1")
        with open(os.path.join(qdir, name + ".tsv"), "w", encoding="utf-8") as f:
            f.write(head + "\n" + "".join("\t".join(t) + "\n" for t in ts))
    c = Counter(t[0] for t in cheap + seq)
    print(f"{len(S)} cases exactly one criterion kills; runs {dict(c)}; own criteria {Counter(s[1] for s in S.values()).most_common()}")


def summary():
    S = state()
    res = {}
    for ln in open(RUNS, encoding="utf-8"):
        f = ln.rstrip("\n").split("\t")
        if f[0] != "rule":
            res.setdefault(f[1], {})[f[0]] = (f[2], f[3])
    lines = ["id\tkey\tcriterion\tsecond criteria (rules)\tundecided runs\tnot run"]
    second, open_, crit_count, crit_left = [], [], Counter(), Counter()
    for rid, (key, own, vd) in S.items():
        r = res.get(rid, {})
        kills = sorted(x for x, (y, _) in r.items() if y == ex.KILL)
        und = sorted(f"{x}:{y}" for x, (y, _) in r.items() if y not in (ex.KILL, ex.NO, "SKIP"))
        needed = [x for x in CHEAP + HEAVY if ex.crit(x) != own and vd[x] == ex.UNKNOWN]
        missing = sorted(x for x in needed if x not in r)
        crit_count[own] += 1
        if kills:
            second.append(rid)
        else:
            crit_left[own] += 1
            if und or missing:
                open_.append(rid)
        lines.append(f"{rid}\t{key}\t{own}\t{','.join(kills) or '-'}\t{','.join(und) or '-'}\t{','.join(missing) or '-'}")
    os.makedirs(OUT, exist_ok=True)
    open(os.path.join(OUT, "summary.tsv"), "w", encoding="utf-8").write("\n".join(lines) + "\n")
    allruns = Counter(y for r in res.values() for (y, _) in r.values())
    kills_by_rule = Counter(x for r in res.values() for x, (y, _) in r.items() if y == ex.KILL)
    rep = [f"cases exactly one criterion kills in the matrix: {len(S)}",
           f"runs: {sum(allruns.values())} {dict(allruns)}",
           f"KILLs by rule: {dict(kills_by_rule)}",
           f"cases with a second criterion now: {len(second)}",
           f"only one criterion still: {len(S) - len(second)} (of them with an undecided or missing run: {len(open_)})",
           "per criterion: only-it before -> after (after counts the cases still with one criterion, undecided incl.)"]
    rep += [f"  {c}\t{crit_count[c]} -> {crit_left[c]}" for c, _ in crit_count.most_common()]
    open(os.path.join(OUT, "summary.out"), "w", encoding="utf-8").write("\n".join(rep) + "\n")
    print("\n".join(rep))


if __name__ == "__main__":
    {"plan": lambda: plan(sys.argv[2]), "summary": summary}[sys.argv[1]]()
