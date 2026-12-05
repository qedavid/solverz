"""Writes build/crosstables.tex: the cross-table counts of §9.2, from the committed outputs of E20 (the Python scan) and
E21 (the independent Rust re-check), plus R112's classification (recorded as numbers in reviews/R112.md, not per hit).
Deterministic: reads files only, sorts every collection. Access a value in LaTeX as \\xt{<key>}; `python crosstables.py`
also prints every key and value. latexmk runs it after figures.py."""
import collections
import os
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parents[3]
E20 = PROBLEM / "experiments" / "E20"
E21 = PROBLEM / "experiments" / "E21"
BUILD = HERE.parents[1] / "build"

OPEN, EXISTS, NONE = "open", "exists", "none"
KILL, STOP = "KILL", "STOP"
UNFINISHED = ("TIMEOUT", "ERR", "MEM")
# target -> the E20 folders whose out/ it combines (t4h: the heavy rules on t4's rows with v <= 5,000)
PY_DIRS = {"t1": ["t1"], "t2": ["t2"], "t3": ["t3"], "t4": ["t4", "t4h"], "t5": ["t5"]}
RS_TARGETS = ["t1", "t2", "t4", "t5"]  # E21 does not run t3
T4_VMAX = 100_000  # E20's t4 scope; E21 runs every v, compared on this scope
T4_EXTRA = "t4_c91l0"  # E21's rerun of the 12 C91L0 keys above its Rule Q bound (out5)
# Families R112 credits to published theorems (F4, F6, F7, F9)
TURYN = {"C5", "C13", "C14", "C23"}  # F9: Turyn's self-conjugacy on a quotient
HALVING = {"C26half", "C26halfOrb"}  # F6: halving + Gordon's own No
RULE_Q = {"C91L0", "C91S"}
RULE_T = {"RuleT", "RuleT79"}
ODD_ORDER = "C8"  # F4: the odd-order bound (Geramita-Geramita-Seberry Wallis)
# R112 (2026-11-30), numbers as printed there; the per-hit lists live only in its scratch run
R112 = {
    "rederived": 700,  # "about 700" hits re-derived independently, 0 errors
    "errors": 0,
    "orbitCount": 407,  # F7: t2 C91 hits explained by AGZ Thm 4.1 (= C9) and orbit sizes
    "certificates": 225,  # F8: sampled self-conjugacy certificates re-checked
    "exhaustive": 4,  # F8: t1 Rule Q cells with no SDS under C9 by exhaustive search
    "byHand": 10,  # F8: hand checks
    "extraValidation": 995,  # F5: existing non-cyclic lambda = 0 SDS, no rule fires
    "oddOrder": 8,  # F4
    "ruleTOnlyUnclear": 303,  # F11/verdict t2: RuleT-only hits rest on the mirror alone
}
KEY_V = re.compile(r"^\w+\((\d+),")


def fmt(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def pct(a: int, b: int) -> str:
    return f"{100 * a / b:.1f}" if b else "--"


def py_lines(target: str):
    """(rule, id, status, tag) for every result line of the target's E20 out/ files."""
    for d in PY_DIRS[target]:
        out = E20 / d / "out"
        for fn in sorted(os.listdir(out)):
            for line in open(out / fn, encoding="utf-8"):
                if line.startswith("#") or not line.strip():
                    continue
                rid, st, tag = line.rstrip("\r\n").split("\t")[:3]
                yield fn[:-4], rid, st, tag


def rs_lines(name: str):
    """(key, status, rule) for every fire in E21's out/<name>.tsv."""
    with open(E21 / "out" / f"{name}.tsv", encoding="utf-8") as f:
        next(f)
        for line in f:
            key, st, rule = line.rstrip("\r\n").split("\t")[:3]
            yield key, st, rule


def rs_rows(target: str) -> dict:
    """Cases per status E21 ran on (its summary's `cases <status>: <n>, ...` lines)."""
    out = {}
    for line in open(E21 / "out" / f"{target}_summary.txt", encoding="utf-8"):
        m = re.match(r"cases (\w+): (\d+),", line)
        if m:
            out[m[1]] = int(m[2])
    return dict(sorted(out.items()))


def row_counts() -> dict:
    out = {}
    with open(E20 / "row_counts.tsv", encoding="utf-8") as f:
        head = next(f).rstrip("\r\n").split("\t")
        for line in f:
            p = line.rstrip("\r\n").split("\t")
            out[p[0]] = {h: int(x) for h, x in zip(head[1:], p[1:])}
    return out


def main() -> None:
    vals: dict[str, str] = {}
    put = lambda k, n: vals.__setitem__(k, fmt(n) if isinstance(n, int) else n)  # noqa: E731
    rows = row_counts()
    tot = collections.Counter()
    for t in PY_DIRS:
        r = rows[t]  # t4: t4h's rows are a subset of t4's
        for s in (EXISTS, OPEN) + ((NONE,) if t == "t1" else ()):  # only t1's scan kept `none` rows
            put(f"{t}.rows.{s}", r[s])
        tot["py.rows.exists"] += r[EXISTS]
        hits, by_rule, none_hit = collections.defaultdict(set), collections.Counter(), set()
        stops, unval = 0, set()
        for rule, rid, st, tag in py_lines(t):
            if tag == KILL and st == OPEN:
                hits[rid].add(rule)
                by_rule[rule] += 1
            elif tag == KILL and st == NONE:
                none_hit.add(rid)
            elif tag == STOP:
                stops += 1
            elif tag in UNFINISHED and st == EXISTS:
                unval.add(rid)
        put(f"{t}.py.hits", len(hits))
        put(f"{t}.py.stops", stops)
        put(f"{t}.py.existsUnvalidated", len(unval))
        if t == "t1":  # t1 is the only target whose `none` rows every rule ran on
            put(f"{t}.py.noneHit", len(none_hit))
        for rule in sorted(by_rule):
            put(f"{t}.py.rule.{rule}", by_rule[rule])
        put(f"{t}.py.turyn", sum(1 for rs in hits.values() if rs & TURYN))
        put(f"{t}.py.halving", sum(1 for rs in hits.values() if rs & HALVING))
        put(f"{t}.py.ruleQ", sum(1 for rs in hits.values() if rs & RULE_Q))
        put(f"{t}.py.ruleTOnly", sum(1 for rs in hits.values() if rs <= RULE_T))
        put(f"{t}.py.oddOrder", sum(1 for rs in hits.values() if ODD_ORDER in rs))
        tot["py.hits"] += len(hits)
        tot["py.turyn"] += sum(1 for rs in hits.values() if rs & TURYN)
        if t not in RS_TARGETS:
            continue
        # E21 on the same rows: open keys of E20's scope (t1: E21 also keeps Tan's 11 as open; t4: v <= T4_VMAX)
        rs_hits, rs_all, rs_rule = collections.defaultdict(set), set(), collections.Counter()
        rs_exists_fired, rs_none_hit, rs_extra = 0, set(), set()
        names = [t] + ([T4_EXTRA] if t == "t4" else [])
        for name in names:
            for key, st, rule in rs_lines(name):
                if st == OPEN:
                    if name == t:
                        rs_all.add(key)
                        rs_rule[rule] += 1
                    else:
                        rs_extra.add(key)
                    if t == "t4" and int(KEY_V.match(key)[1]) > T4_VMAX:
                        continue
                    rs_hits[key].add(rule)
                elif st == EXISTS:
                    rs_exists_fired += 1
                elif name == t:
                    rs_none_hit.add(key)
        if t == "t1":  # restrict to E20's open rows (E21 cannot tell Tan's Table 4 rows apart)
            py_open = {line.split("\t")[0] for line in open(E20 / "t1" / "rows.tsv", encoding="utf-8")
                       if line.split("\t")[2:3] == [OPEN]}
            rs_hits = {k: v for k, v in rs_hits.items() if k in py_open}
        both = set(hits) & set(rs_hits)
        put(f"{t}.rs.hits", len(rs_hits))
        put(f"{t}.rs.hitsAll", len(rs_all))
        if t == "t4":
            put(f"{t}.rs.extraRuleQ", len(rs_extra))
            put(f"{t}.vmax", T4_VMAX)  # E20's scope; above it only E21 ran
            put(f"{t}.rs.hitsLarge", sum(int(KEY_V.match(key)[1]) > T4_VMAX for key in rs_all))
        for s, n in rs_rows(t).items():
            put(f"{t}.rs.rows.{s}", n)
            tot[f"rs.rows.{s}"] += n if s == EXISTS else 0
        put(f"{t}.rs.existsFired", rs_exists_fired)
        put(f"{t}.rs.noneHit", len(rs_none_hit))
        for rule in sorted(rs_rule):
            put(f"{t}.rs.rule.{rule}", rs_rule[rule])
        put(f"{t}.both", len(both))
        put(f"{t}.pyOnly", len(set(hits) - set(rs_hits)))
        put(f"{t}.rsOnly", len(set(rs_hits) - set(hits)))
        put(f"{t}.reproducedPct", pct(len(both), len(hits)))
        tot["both"] += len(both)
        tot["py.hitsRs"] += len(hits)
        tot["rsOnly"] += len(set(rs_hits) - set(hits))
        tot["pyOnly"] += len(set(hits) - set(rs_hits))
    put("all.py.hits", tot["py.hits"])
    put("all.py.rows.exists", tot["py.rows.exists"])
    put("all.rs.rows.exists", tot["rs.rows.exists"])
    put("all.both", tot["both"])
    put("all.rsOnly", tot["rsOnly"])
    put("all.pyOnly", tot["pyOnly"])
    put("all.py.turyn", tot["py.turyn"])
    put("all.reproducedPct", pct(tot["both"], tot["py.hitsRs"]))
    for k, n in R112.items():
        put(f"r112.{k}", n)
    BUILD.mkdir(exist_ok=True)
    tex = ["% generated by data/crosstables/crosstables.py from experiments/E20, E21 and R112; do not edit\n",
           "\\providecommand{\\xt}[1]{\\csname xt@#1\\endcsname}\n"]
    tex += [f"\\expandafter\\def\\csname xt@{k}\\endcsname{{{v}}}\n" for k, v in sorted(vals.items())]
    (BUILD / "crosstables.tex").write_text("".join(tex), encoding="utf-8", newline="\n")
    for k, v in sorted(vals.items()):
        print(f"{k}\t{v.replace('{,}', ',')}")


if __name__ == "__main__":
    main()
