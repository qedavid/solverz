"""Writes build/numbers.tex from instances.csv and solutions.md as they are at the paper's baseline tag,
so a rebuild always gives the same numbers. latexmk runs it before every build; every number in the text comes from here."""
import csv
import io
import math
import re
import subprocess
from collections import Counter
from pathlib import Path

PROBLEM = Path(__file__).resolve().parents[2]
BASELINE = "signed-difference-sets/p2-baseline-4"  # git tag of the data the paper reports
BUILD = Path(__file__).parent / "build"
NOLOSS = Path(__file__).parent / "data" / "noloss"  # the no-loss Ma test (D14x), reused unchanged
GORDON_UPDATE = Path(__file__).parent / "data" / "gordon-0363d5b.tsv"  # our Solution rows Gordon's 0363d5b decided (working file: not in BASELINE yet)
JOHNSON_CERTIFIED = Path(__file__).parent / "data" / "census" / "johnson_certified.tsv"  # Johnson's sets for cases open here, certified in Lean as his (id, lean)
OPEN_IN_SOURCE = "Open"
HE_WU_MARKS = ("He-Wu", "He–Wu")
NONE, EXISTS = "none", "exists"


def baseline_text(rel: str) -> str:
    """A file of the problem folder as it is at BASELINE."""
    return subprocess.run(["git", "show", f"{BASELINE}:./{rel}"], cwd=PROBLEM, check=True,
                          capture_output=True, encoding="utf-8").stdout


def fmt(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def macro(name: str, value: str) -> str:
    return f"\\newcommand{{\\{name}}}{{{value}}}\n"


def keyed(prefix: str, key: str, value: str) -> str:
    """A macro named by a key that need not be a valid control-sequence name (\\zrows{Z11}, \\lrows{ParityRows})."""
    return f"\\expandafter\\def\\csname {prefix}{key}\\endcsname{{{value}}}\n"


def johnson_certified(opened: list[dict]) -> set[str]:
    """Ids of JOHNSON_CERTIFIED that are not ours at the baseline: cases open after He and Wu, open at the baseline or
    already recorded there as Lean without a Solution. They leave the open count as decided elsewhere (Johnson's, not
    ours). A case that is a Solution of ours at the baseline counts as ours (N28227, Z111); his set stays certified."""
    with JOHNSON_CERTIFIED.open(encoding="utf-8") as f:
        ids = [r["id"] for r in csv.DictReader(f, delimiter="\t")]
    by_id = {r["id"]: r for r in opened}
    assert len(set(ids)) == len(ids), "johnson_certified.tsv lists a case twice"
    out = set()
    for i in ids:
        r = by_id.get(i)
        assert r, f"{i}: not a case open in Gordon's table"
        if r["solution"]:
            assert r["status"] == EXISTS, f"{i}: certified as Johnson's set, but ours says {r['status']}"
            continue
        assert r["status"] == "open" or r["lean"], f"{i}: not a case open here"
        out.add(i)
    return out


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(baseline_text("instances.csv"))))
    opened = [r for r in rows if r["source"].startswith(OPEN_IN_SOURCE)]
    johnson = johnson_certified(opened)
    he_wu = [r for r in opened if not r["lean"] and any(m in r["evidence"] for m in HE_WU_MARKS)]
    ours = [r for r in opened if r["lean"] and r["solution"]]
    lean_other = [r for r in opened if r["lean"] and not r["solution"] and r["id"] not in johnson]  # corrections, rows decided upstream first
    still_open = [r for r in opened if r["status"] == "open" and r["id"] not in johnson]
    ours_status = Counter(r["status"] for r in ours)
    solutions = re.findall(r"^\| Z(\d+) \|", baseline_text("solutions.md"), re.M)
    corr = [l.split("|") for l in baseline_text("corrections.md").splitlines() if re.match(r"^\| N\d", l)]
    corr_open = sum(len(re.findall(r"N\d+", c[1])) for c in corr if c[2].strip().startswith(OPEN_IN_SOURCE))
    corr_other = sum(len(re.findall(r"N\d+", c[1])) for c in corr if not c[2].strip().startswith(OPEN_IN_SOURCE))
    upstream_only = [r for r in opened if r["status"] != "open" and not r["lean"] and r not in he_wu]

    out = [
        macro("baselineTag", BASELINE),
        macro("tableRows", fmt(len(rows))),
        macro("tableNone", fmt(sum(r["status"] == NONE for r in rows))),
        macro("tableExists", fmt(sum(r["status"] == EXISTS for r in rows))),
        macro("sourceOpen", fmt(len(opened))),
        macro("heWuSettled", fmt(len(he_wu))),
        macro("openAfterHeWu", fmt(len(opened) - len(he_wu))),
        macro("ourRows", fmt(len(ours))),
        macro("ourNone", fmt(ours_status[NONE])),
        macro("ourExists", fmt(ours_status[EXISTS])),
        macro("ourShare", f"{100 * len(ours) / (len(opened) - len(he_wu)):.1f}"),
        macro("leanOther", fmt(len(lean_other))),
        macro("johnsonCertified", fmt(len(johnson))),
        macro("stillOpen", fmt(len(still_open))),
        macro("solutionCount", fmt(len(solutions))),
        macro("correctionsOpen", fmt(corr_open)),
        macro("correctionsOther", fmt(corr_other)),
        macro("gordonOwn", fmt(len(upstream_only))),
    ]
    # our Solution rows that Gordon's database update 0363d5b (2026-11-12) also decided
    decided = list(csv.DictReader(GORDON_UPDATE.open(encoding="utf-8"), delimiter="\t"))
    decided_status = Counter(r["our_status"] for r in decided)
    out += [macro("gordonDecided", fmt(len(decided))),
            macro("gordonDecidedNone", fmt(decided_status[NONE])),
            macro("gordonDecidedExists", fmt(decided_status[EXISTS]))]
    # cases with a set that a non-cyclic Ma lemma without loss would wrongly exclude (section 2, the remark after Ma's lemma)
    import sys
    sys.path.insert(0, str(NOLOSS))
    from noloss import KEY, analyse
    def noloss_fires(r):
        m = KEY.match(r["key"])
        v, k, lam = map(int, m.group(1, 2, 3))
        return max((x[7] for x in analyse(v, k, lam, list(map(int, m.group(4).split(","))))), default=0.0) > 1
    out.append(macro("noLossExists", fmt(sum(1 for r in rows if r["status"] == EXISTS and noloss_fires(r)))))
    # rows per Solution and per Lean row module (the second component of the Lean name), our rows only
    out += [keyed("zrows", z, fmt(c)) for z, c in sorted(Counter(r["solution"] for r in ours).items())]
    modules = Counter(r["lean"].split(".")[1] for r in ours if r["lean"].count(".") >= 2)
    out += [keyed("lrows", m, fmt(c)) for m, c in sorted(modules.items())]
    # the open cases: by order, group type, and whether n is a square; the smallest ones
    def parse(key: str):
        m = re.match(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)", key)
        v, k, lam, g = m.groups()
        return int(v), int(k), int(lam), [int(x) for x in g.split(",")]
    bands = [(0, 100), (100, 200), (200, 300), (300, 400), (400, 500)]
    names = ["A", "B", "C", "D", "E"]
    parsed = [parse(r["key"]) for r in still_open]
    for name, (lo, hi) in zip(names, bands):
        out.append(macro(f"openBand{name}", fmt(sum(1 for v, *_ in parsed if lo <= v < hi))))
    out.append(macro("openCyclic", fmt(sum(1 for *_, g in parsed if len(g) == 1))))
    out.append(macro("openNonCyclic", fmt(sum(1 for *_, g in parsed if len(g) > 1))))
    out.append(macro("openGcd", fmt(sum(1 for v, k, lam, g in parsed if math.gcd(v, k - lam) > 1))))
    out.append(macro("openSquare", fmt(sum(1 for v, k, lam, g in parsed if round((k - lam) ** 0.5) ** 2 == k - lam))))
    smallest = sorted(parsed, key=lambda t: (t[0], t[1]))[:6]
    out.append(macro("openSmallest", ", ".join(
        f"$({v},{k},{lam})$ in " + r"$\mathbb{Z}_{" + "}\\times\\mathbb{Z}_{".join(map(str, g)) + "}$" for v, k, lam, g in smallest)))
    # the Lean library at the baseline: files and size
    tree = subprocess.run(["git", "ls-tree", "-r", "-l", BASELINE, "--", "lean/"], cwd=PROBLEM, check=True,
                          capture_output=True, encoding="utf-8").stdout.splitlines()
    lean = [line.split() for line in tree if line.endswith(".lean")]
    out += [macro("leanFiles", fmt(len(lean))),
            macro("leanMB", f"{sum(int(f[3]) for f in lean) / 1e6:.0f}")]
    BUILD.mkdir(exist_ok=True)
    (BUILD / "numbers.tex").write_text("".join(out), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
