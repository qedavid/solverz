"""Writes build/numbers.tex from instances.csv and solutions.md as they are at the paper's baseline tag,
so a rebuild always gives the same numbers. latexmk runs it before every build; every number in the text comes from here.

The reference for every count is version 2.0 of Gordon's table (commit 0363d5b, data/census/gordon-v2.tsv; the user,
2026-12-05): `split()` divides its open cases into ours, those decided by published work, those decided by Johnson's
sets (certified here) and those not settled here. The other generators take their cases from `split()`."""
import csv
import io
import math
import re
import subprocess
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

PROBLEM = Path(__file__).resolve().parents[2]
BASELINE = "signed-difference-sets/p2-baseline-7"  # git tag of the data the paper reports
BUILD = Path(__file__).parent / "build"
NOLOSS = Path(__file__).parent / "data" / "noloss"  # the no-loss Ma test (D14x), reused unchanged
GORDON_UPDATE = Path(__file__).parent / "data" / "gordon-0363d5b.tsv"  # our Solution rows Gordon's 0363d5b decided (working file: not in BASELINE yet)
JOHNSON_CERTIFIED = Path(__file__).parent / "data" / "census" / "johnson_certified.tsv"  # Johnson's sets for cases open here, certified in Lean as his (id, lean)
GORDON_V2_TSV = Path(__file__).parent / "data" / "census" / "gordon-v2.tsv"  # version 2.0 (0363d5b), the reference: key, status, ...
LITERATURE_TSV = Path(__file__).parent / "data" / "census" / "literature.tsv"  # sets in print before every repository (FMX 2016)
OPEN_IN_SOURCE = "Open"
V2_OPEN = "Open"  # gordon-v2.tsv `status` of an open case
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


def correction_rows() -> list[list[str]]:
    """corrections.md at the baseline: its table rows, split at the bars."""
    return [l.split("|") for l in baseline_text("corrections.md").splitlines() if re.match(r"^\| N\d", l)]


def corrections_open() -> set[str]:
    """Ids of the cases version 1.2 lists as open that published results decide (corrections.md)."""
    return {i for c in correction_rows() if c[2].strip().startswith(OPEN_IN_SOURCE) for i in re.findall(r"N\d+", c[1])}


def literature() -> set[str]:
    """Ids of the sets in print before every repository (data/census/literature.tsv)."""
    with LITERATURE_TSV.open(encoding="utf-8") as f:
        return {r["id"] for r in csv.DictReader(f, delimiter="\t")}


def v2_status() -> dict[str, str]:
    """Version 2.0's status of every case, by key (Yes, All, No, Open)."""
    with GORDON_V2_TSV.open(encoding="utf-8") as f:
        return {r["key"]: r["status"] for r in csv.DictReader(f, delimiter="\t")}


@dataclass(frozen=True)
class Split:
    """The cases open in version 2.0 (the reference), each in exactly one part."""
    reference: list[dict]  # open in version 2.0
    ours: list[dict]  # our Solutions among them, less those published results decide
    published: list[dict]  # decided by published results: the corrections still open there and the sets in print
    johnson: set[str]  # ids decided by Johnson's sets, certified here (johnson_certified)
    still_open: list[dict]  # not settled here


def split(rows: list[dict]) -> Split:
    v2 = v2_status()
    assert set(v2) == {r["key"] for r in rows}, "version 2.0's cases are not exactly ours"
    reference = [r for r in rows if v2[r["key"]] == V2_OPEN]
    assert all(r["source"].startswith(OPEN_IN_SOURCE) for r in reference), "a case open in v2.0 was decided in v1.2"
    in_print = corrections_open() | literature()
    published = [r for r in reference if r["id"] in in_print]
    assert all(r["lean"] for r in published), "a published result not checked here"
    ours = [r for r in reference if r["lean"] and r["solution"] and r["id"] not in in_print]
    johnson = johnson_certified(reference)
    still_open = [r for r in reference if r["status"] == "open" and r["id"] not in johnson]
    parts = [{r["id"] for r in ours}, {r["id"] for r in published}, johnson, {r["id"] for r in still_open}]
    assert sum(map(len, parts)) == len(reference) == len(set().union(*parts)), "the parts of v2.0's open cases overlap or miss one"
    return Split(reference, ours, published, johnson, still_open)


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(baseline_text("instances.csv"))))
    opened = [r for r in rows if r["source"].startswith(OPEN_IN_SOURCE)]
    he_wu = [r for r in opened if not r["lean"] and any(m in r["evidence"] for m in HE_WU_MARKS)]
    s = split(rows)
    ours, johnson, still_open = s.ours, s.johnson, s.still_open
    lean_other = [r for r in opened if r["lean"] and not r["solution"] and r["id"] not in johnson]  # v1.2: corrections, rows decided upstream first
    ours_status = Counter(r["status"] for r in ours)
    solutions = re.findall(r"^\| Z(\d+) \|", baseline_text("solutions.md"), re.M)
    corr = correction_rows()
    corr_open = sum(len(re.findall(r"N\d+", c[1])) for c in corr if c[2].strip().startswith(OPEN_IN_SOURCE))
    corr_other = sum(len(re.findall(r"N\d+", c[1])) for c in corr if not c[2].strip().startswith(OPEN_IN_SOURCE))
    upstream_only = [r for r in opened if r["status"] != "open" and not r["lean"] and r not in he_wu]
    lit = literature()
    lit_ours = [r for r in rows if r["id"] in lit and r["lean"] and r["solution"]]  # our Solutions that are sets in print

    out = [
        macro("baselineTag", BASELINE),
        macro("tableRows", fmt(len(rows))),
        macro("tableNone", fmt(sum(r["status"] == NONE for r in rows))),
        macro("tableExists", fmt(sum(r["status"] == EXISTS for r in rows))),
        macro("sourceOpen", fmt(len(opened))),
        macro("heWuSettled", fmt(len(he_wu))),
        macro("openSnapshot", fmt(len(opened) - len(he_wu))),  # v1.2 less He and Wu (e3bf810): where the work started
        macro("openAfterHeWu", fmt(len(s.reference))),  # the reference: open in version 2.0
        macro("ourRows", fmt(len(ours))),
        macro("ourNone", fmt(ours_status[NONE])),
        macro("ourExists", fmt(ours_status[EXISTS])),
        macro("ourShare", f"{100 * len(ours) / len(s.reference):.1f}"),
        macro("leanOther", fmt(len(lean_other))),
        macro("johnsonCertified", fmt(len(johnson))),
        macro("stillOpen", fmt(len(still_open))),
        macro("solutionCount", fmt(len(solutions))),
        macro("correctionsOpen", fmt(len(s.published))),  # open in v2.0, decided by published results
        macro("correctionsVoneOpen", fmt(corr_open)),  # open in v1.2, decided by published results (corrections.md)
        macro("correctionsOther", fmt(corr_other)),
        macro("literatureOurs", fmt(len(lit_ours))),
        macro("literatureOpen", fmt(sum(r["id"] in lit for r in s.published))),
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
