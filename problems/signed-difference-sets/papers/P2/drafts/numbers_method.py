"""Patch for numbers.py: the macros of the Method section (drafts/method.tex). Merge `method_macros()` into numbers.py's main
(`out += method_macros()`); until then `python drafts/numbers_method.py` writes build/numbers_method.tex for a preview.

Sources, all in the repository: the problem at the baseline tag (instances.csv, the Lean library, lean-toolchain, lakefile.toml);
data/scope.tsv (the appendix's scope column); data/method/stats.json (stats.py at the tag) and data/method/build_times.tsv
(build_times.py from the build logs); data/reach.tsv and data/reach-scan/matrix/. The worked certificate is re-evaluated here from
its Lean data, and every value the text prints by hand is asserted against that evaluation.
"""
import csv
import importlib.util
import json
import re
from collections import Counter
from pathlib import Path

P2 = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location("p2numbers", P2 / "numbers.py")  # not `import numbers`: stdlib name
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)

DATA = P2 / "data"
SCOPE = DATA / "scope.tsv"
STATS = DATA / "method" / "stats.json"
TIMES = DATA / "method" / "build_times.tsv"
REACH = DATA / "reach.tsv"
MATRIX = DATA / "reach-scan" / "matrix"
PRELIMINARIES = P2 / "sections" / "preliminaries.tex"
LABEL = re.compile(r"\\label\{((?:thm|lem|prop|cor|ex):[^}]*)\}")
AS_STATED, SPECIAL, CHECKER = "as stated", "special form", "checker"
ROOT_MODULE = "SignedDifferenceSets"
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
EXISTS = "exists"
HOUR = 3600

# the worked certificate (method.tex, "A certificate, end to end")
EX_ID = "N290"
EX_MODULE = "BoxRows.Part01"
EX_LIST = "part01"
EX_CHECK = {  # value printed in method.tex -> name; asserted against the evaluation below
    "v": 45, "k": 37, "lam": 21, "n": 16, "s": 31, "p": 2, "j": 2, "i": 1, "N": 9, "c": 5, "q": 4, "Q": 121,
    "pairs": 8, "fail_congruence": 6,
}
EX_BOX = {(31, 3): (1, 1, -2, 0, -2), (-31, 1): (-10, 12, -1, 1, 9)}  # (s', t0) -> (S1, S2, l, u, bound), as printed


def group_tex(ms: list[int]) -> str:
    return r"\mathbb{Z}_{" + r"}\times\mathbb{Z}_{".join(map(str, ms)) + "}"


def case_tex(key: str) -> str:
    """`SDS(45,37,21,[3,15])` -> `$(45,37,21)$ in $\\mathbb{Z}_{3}\\times\\mathbb{Z}_{15}$`."""
    v, k, lam, ms = KEY.match(key).groups()
    return f"$({v},{k},{lam})$ in ${group_tex([int(m) for m in ms.split(',')])}$"


def short(mod: str) -> str:
    return mod.removeprefix(ROOT_MODULE + ".")


def scope_macros() -> list[str]:
    rows = list(csv.DictReader(SCOPE.open(encoding="utf-8"), delimiter="\t"))
    known = set(LABEL.findall(PRELIMINARIES.read_text(encoding="utf-8")))
    verdicts = Counter(r["verdict"] for r in rows)
    assert set(verdicts) <= {AS_STATED, SPECIAL, CHECKER}, verdicts
    known_v = Counter(r["verdict"] for r in rows if r["label"] in known)
    return [nb.macro("scopeStatements", nb.fmt(len(rows))),
            nb.macro("scopeAsStated", nb.fmt(verdicts[AS_STATED])),
            nb.macro("scopeSpecial", nb.fmt(verdicts[SPECIAL])),
            nb.macro("scopeChecker", nb.fmt(verdicts[CHECKER])),
            nb.macro("scopeKnown", nb.fmt(sum(known_v.values()))),
            nb.macro("scopeKnownAsStated", nb.fmt(known_v[AS_STATED]))]


def ours() -> tuple[list[dict], dict[str, str], list[dict]]:
    rows = list(csv.DictReader(nb.io.StringIO(nb.baseline_text("instances.csv"))))
    keys = {r["id"]: r["key"] for r in rows}
    mine = [r for r in rows if r["source"].startswith(nb.OPEN_IN_SOURCE) and r["lean"] and r["solution"]]
    return mine, keys, rows


def library_macros(keys: dict[str, str], mine: list[dict]) -> list[str]:
    st = json.loads(STATS.read_text(encoding="utf-8"))
    assert st["baseline"] == nb.BASELINE
    root = st["baseline_root"]
    cert_id, cert_bytes = st["cert_bytes_max"]
    longest, longest_s = root["top"][0][0], root["top"][0][1]
    longest_cases = st["cases_of_top_modules"][longest]
    nodes, nodes_mod = st["nodes_max"]
    nodes_id = re.search(r"\.(N\d+)$", nodes_mod).group(1)
    times = {r["module"]: int(r["seconds"]) for r in csv.DictReader(TIMES.open(encoding="utf-8"), delimiter="\t")}
    return [
        nb.macro("leanRootModules", nb.fmt(st["closure_modules"])),
        nb.macro("leanRootMB", f"{st['closure_bytes'] / 1e6:.0f}"),
        nb.macro("leanRowModules", nb.fmt(st["row_modules"])),
        nb.macro("leanCaseTheorems", nb.fmt(len({r["lean"] for r in mine}))),  # distinct theorems our cases cite
        nb.macro("certCases", nb.fmt(st["cases_with_attributed_bytes"])),
        nb.macro("certMedianBytes", nb.fmt(round(st["cert_bytes_median"]))),
        nb.macro("certNinetyBytes", nb.fmt(st["cert_bytes_p90"])),
        nb.macro("certMaxKB", nb.fmt(round(cert_bytes / 1e3))),
        nb.macro("certMaxCase", case_tex(keys[cert_id])),
        nb.macro("buildTimedModules", nb.fmt(root["with_log_time"])),
        nb.macro("buildHours", f"{root['sum_seconds'] / HOUR:.0f}"),
        nb.macro("buildMedianSeconds", nb.fmt(round(root["median_seconds"]))),
        nb.macro("buildLongestHours", f"{longest_s / HOUR:.1f}"),
        nb.macro("buildLongestCases", nb.fmt(len(longest_cases))),
        nb.macro("buildLongestCase", case_tex(keys[longest_cases[0]])),
        nb.macro("searchMaxNodes", nb.fmt(nodes)),
        nb.macro("searchMaxCase", case_tex(keys[nodes_id])),
        nb.macro("searchMaxMinutes", nb.fmt(round(times[nodes_mod] / 60))),
        nb.macro("certExSeconds", nb.fmt(times[f"{ROOT_MODULE}.{EX_MODULE}"])),
    ]


def floordiv(a: int, b: int) -> int:
    """Lean's `Int` `/` (Euclidean); equals floor division for the positive divisors used here."""
    assert b > 0
    return a // b


def moments_ok(N: int, q: int, s: int, Q: int, t0: int) -> bool:
    """`MomentsOk` of Moments.lean."""
    if (s - N * t0) % q or (Q - 2 * t0 * s + N * t0 ** 2) % q ** 2:
        return False
    S1, S2 = floordiv(s - N * t0, q), floordiv(Q - 2 * t0 * s + N * t0 ** 2, q ** 2)
    m = floordiv(S1, N)
    var = S2 - 2 * m * S1 + N * m ** 2
    return (S2 - S1) % 2 == 0 and S1 - N * m <= var and var != 0


def box_terms(N: int, q: int, s: int, Q: int, t0: int, c: int) -> tuple[int, int, int, int, int]:
    """S1, S2, l, u and the right side of `BoxOk` of Box.lean."""
    S1, S2 = floordiv(s - N * t0, q), floordiv(Q - 2 * t0 * s + N * t0 ** 2, q ** 2)
    lo, hi = -floordiv(c + t0, q), floordiv(c - t0, q)
    return S1, S2, lo, hi, (lo + hi) * S1 - N * lo * hi


def example_macros(keys: dict[str, str]) -> list[str]:
    """Re-evaluates `ScCert.BoxKills` (BoxCheck.lean) on the example's entry, read from the Lean file at the tag."""
    text = nb.baseline_text(f"lean/{ROOT_MODULE}/{EX_MODULE.replace('.', '/')}.lean")
    body = text[text.index(f"def {EX_LIST} "):]
    entries = []
    for line in body.splitlines()[1:]:  # one entry per line; the last one closes the list with `]`
        entries.append(line.strip().removesuffix(",").removesuffix("]"))
        if line.endswith("]"):
            break
    assert all(e.startswith("(⟨") and e.endswith("⟩)") for e in entries)
    num = int(EX_ID[1:])
    entry = next(e for e in entries if e.startswith(f"(⟨{num}, "))
    nums = [list(map(int, g.split(", "))) if g else [] for g in re.findall(r"\[([\d, ]*)\]", entry)]
    scal = [int(x) for x in re.findall(r"-?\d+", re.sub(r"\[[\d, ]*\]", "", entry))]
    _, k, lam, p, j, i, s = scal
    ms, ds = nums
    v, N = nb.math.prod(ms), nb.math.prod(ds)
    c, q, Q = v // N, p ** j, k + lam * (v // N - 1)
    got = {"v": v, "k": k, "lam": lam, "n": k - lam, "s": s, "p": p, "j": j, "i": i, "N": N, "c": c, "q": q, "Q": Q}
    assert keys[EX_ID] == f"SDS({v},{k},{lam},[{','.join(map(str, ms))}])"
    assert s ** 2 == k + lam * (v - 1) and (k - lam) % p ** (2 * j) == 0
    assert all(m % d == 0 for d, m in zip(ds, ms)) and all((p ** i + 1) % d == 0 for d in ds)
    pairs = [(sp, t0) for sp in (s, -s) for t0 in range(q)]
    cong_fail = [pr for pr in pairs if (pr[0] - N * pr[1]) % q]
    passed = [pr for pr in pairs if pr not in cong_fail]
    got |= {"pairs": len(pairs), "fail_congruence": len(cong_fail)}
    assert got == EX_CHECK, (got, EX_CHECK)
    for sp, t0 in passed:  # these pass the moments test and fail the box bound, with the printed values
        assert moments_ok(N, q, sp, Q, t0)
        terms = box_terms(N, q, sp, Q, t0, c)
        assert terms == EX_BOX[(sp, t0)], (sp, t0, terms)
        assert terms[1] > terms[4]
    assert set(passed) == set(EX_BOX)
    return [nb.macro("certExRows", nb.fmt(len(entries))),
            nb.macro("certExBytes", nb.fmt(len(entry.encode("utf-8"))))]


def reach_macros() -> list[str]:
    criteria = list(csv.DictReader(REACH.open(encoding="utf-8"), delimiter="\t"))
    statuses = Counter(line.split("\t")[1] for f in MATRIX.glob("*.tsv") for line in f.open(encoding="utf-8") if "\t" in line)
    assert statuses[EXISTS] == 0, "a criterion fired on a case with a known set"
    return [nb.macro("reachCriteria", nb.fmt(len(criteria)))]


def pin_macros(rows: list[dict]) -> list[str]:
    toolchain = nb.baseline_text("../../lean-toolchain").strip()
    mathlib = re.search(r'name = "mathlib"[^\[]*?rev = "([^"]+)"', nb.baseline_text("../../lakefile.toml")).group(1)
    db = {r["source"].split("@")[1] for r in rows if "@" in r["source"]}
    assert len(db) == 1, db
    commit = nb.subprocess.run(["git", "rev-parse", "--short", nb.BASELINE + "^{commit}"], cwd=nb.PROBLEM, check=True,
                               capture_output=True, encoding="utf-8").stdout.strip()
    return [nb.macro("leanVersion", toolchain.split(":")[1].removeprefix("v")),
            nb.macro("mathlibRev", mathlib.removeprefix("v")),
            nb.macro("baselineCommit", commit),
            nb.macro("dbCommit", db.pop())]


def method_macros() -> list[str]:
    mine, keys, rows = ours()
    return scope_macros() + library_macros(keys, mine) + example_macros(keys) + reach_macros() + pin_macros(rows)


if __name__ == "__main__":
    nb.BUILD.mkdir(exist_ok=True)
    out = method_macros()
    (nb.BUILD / "numbers_method.tex").write_text("".join(out), encoding="utf-8", newline="\n")
    print("".join(out))
