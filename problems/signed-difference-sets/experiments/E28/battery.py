"""E28: the nonexistence tests of the reach scan (E26) on the cases with a set that the scan did not test.

python battery.py z110   every rule of the scan's registry (and C91Q2) on the four Z110 sets N14598, N14599, N14600,
                         N14602 (open when the scan ran, so never tested) -> z110.tsv
python battery.py gaps   the rules the scan stopped early (RuleT, RuleT79, C91S, C26halfOrb) and C91Q2 on every
                         `exists` case beyond the rule's scanned prefix -> gaps.tsv
A KILL on a case with a set is a wrong test (the set is Lean-checked). Runs reuse E27's executor: one process per
(case, rule), below-normal priority, at most 4 at a time, CAP seconds each.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "E27"))
import examples as ex  # noqa: E402

Z110 = ("N14598", "N14599", "N14600", "N14602")
PARTIAL = ("RuleT", "RuleT79", "C91S", "C26halfOrb")


def summary(res, rows, name):
    kills = sorted(k for k, x in res.items() if x[0] == ex.KILL)
    und = sorted(k for k, x in res.items() if x[0] not in (ex.KILL, ex.NO))
    lines = [f"{name}: {len(res)} (case, rule) runs on {len(rows)} cases; KILL {len(kills)} {kills}; "
             f"undecided (timeout, node cap, error) {len(und)}"] + [f"  {k}: {res[k]}" for k in und]
    open(os.path.join(HERE, name + ".out"), "w", encoding="utf-8").write("\n".join(lines) + "\n")
    print("\n".join(lines))


def gap_tasks(rows):
    M = ex.matrix()
    rs = [r for r in rows if r["status"] == "exists"]
    tasks = []
    for r in rs:
        v = ex.parse(r["key"])[0]
        for rule in PARTIAL:
            V = M[rule][2]
            if V is not None and v > V or r["id"] in M[rule][1]:
                tasks.append((rule, r["id"], r["key"]))
        if v > ex.VAL_MAX_V:  # Q2 up to VAL_MAX_V: E27's validation
            tasks.append(("C91Q2", r["id"], r["key"]))
    return rs, [t for t in tasks if t[1] not in Z110]  # Z110: done by `z110`


def main():
    import registry
    rows = ex.table()
    if sys.argv[1] == "z110":
        rs = [r for r in rows if r["id"] in Z110]
        assert len(rs) == 4 and all(r["status"] == "exists" for r in rs)
        tasks = [(rule, r["id"], r["key"]) for r in rs for rule in registry.FN]
    elif sys.argv[1] == "gaps-pool":
        # night run (2026-12-01): the gaps as a task file for ../E26/pool.py, 60 s and 2 GB per run
        rs, tasks = gap_tasks(rows)
        head = f"#out={os.path.relpath(os.path.join(HERE, 'gaps.tsv'), ex.PROB)} cap_s=60 cap_mb=2048 free_mb=6144 max_workers=1"
        with open(os.path.join(sys.argv[2], "2_e28gaps.tsv"), "w", encoding="utf-8") as f:
            f.write(head + "\n" + "".join(f"{a}\t{b}\t{c}\t-\n" for a, b, c in tasks))
        print(len(tasks), "tasks on", len(rs), "exists cases")
        return
    elif sys.argv[1] == "gaps-summary":
        rs, tasks = gap_tasks(rows)
        res = {}
        for ln in open(os.path.join(HERE, "gaps.tsv"), encoding="utf-8"):
            f = ln.rstrip("\n").split("\t")
            if f[0] != "rule":
                res[(f[0], f[1])] = tuple(f[2:5])
        miss = [t for t in tasks if (t[0], t[1]) not in res]
        summary({k: v for k, v in res.items() if k in {(t[0], t[1]) for t in tasks}}, rs, "gaps")
        print("not run:", len(miss))
        return
    else:
        rs, tasks = gap_tasks(rows)
    ex.OUT = os.path.join(HERE, sys.argv[1] + ".tsv")
    ex.CAP = 300
    res = ex.run_tasks(tasks)
    summary({k: v for k, v in res.items() if (k[0], k[1]) in {(t[0], t[1]) for t in tasks}}, rs, sys.argv[1])


if __name__ == "__main__":
    ex.low_priority()
    main()
