"""Writes build/method.tex: the macros of Section 10 (sections/method.tex). latexmk runs it after numbers.py.

Sources, all committed: data/method/size.json (size.py: the library at the baseline tag, build logs), data/method/
keycheck.json (keycheck.py: case statements against the keys), data/method/build_times.tsv, data/method/axioms/AxAll.out
(the scan of all constants) and data/method/example.out (Lean's output for example.lean, the worked case); the worked case's
entry is read from its Lean file at the baseline tag, re-evaluated here, and every value the text prints is asserted.
Also writes build/method-statement.lean, the two definitions of Statement.lean that Section 10 prints, and
build/method-axioms.txt, the line of example.out it prints.
"""
import csv
import importlib.util
import json
import math
import re
import subprocess
from pathlib import Path

P2 = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("p2numbers", P2 / "numbers.py")  # not `import numbers`: stdlib name
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)

METHOD = P2 / "data" / "method"
SIZE = METHOD / "size.json"
KEYCHECK = METHOD / "keycheck.json"
TIMES = METHOD / "build_times.tsv"
AXIOM_SCAN = METHOD / "axioms" / "AxAll.out"
AXIOM_SCAN_TAG = "signed-difference-sets/p2-baseline-8"  # the tag AxAll.out was run at (2026-12-07; same output as at p2-baseline-7)
EXAMPLE_OUT = METHOD / "example.out"  # Lean's output for data/method/example.lean
ROOT_MODULE = "SignedDifferenceSets"
STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
HOUR = 3600
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")

# the worked case (method.tex, "How a case is certified")
EX_ID = "N290"
EX_MODULE = "BoxRows.Part01"
EX_LIST = "part01"
EX_THEOREM = f"{ROOT_MODULE}.BoxRows.part01_not_hasSDS"
EX_CHECK = {  # the values method.tex prints, asserted against the evaluation below
    "v": 45, "k": 37, "lam": 21, "n": 16, "s": 31, "p": 2, "j": 2, "i": 1, "N": 9, "c": 5, "q": 4, "Q": 121,
    "pairs": 8, "fail_congruence": 6,
}
EX_BOX = {(31, 3): (1, 1, -2, 0, -2), (-31, 1): (-10, 12, -1, 1, 9)}  # (s', t0) -> (S1, S2, l-, l+, bound), as printed


def short(mod: str) -> str:
    return mod.removeprefix(ROOT_MODULE + ".")


def size_macros() -> list[str]:
    st = json.loads(SIZE.read_text(encoding="utf-8"))
    assert st["ref"] == nb.BASELINE, "size.json is not from the baseline tag: rerun data/method/size.py"
    root, case, theory, build, peak = st["root"], st["case"], st["theory"], st["build"], st["peak"]
    assert root["files"] == case["files"] + theory["files"]
    assert st["forbidden_in_root"] == 0, "sorry, native_decide or an axiom in the root's sources"
    return [
        nb.macro("leanRootFiles", nb.fmt(root["files"])),
        nb.macro("leanOutsideFiles", nb.fmt(st["all"]["files"] - root["files"])),
        nb.macro("leanRootLines", nb.fmt(root["lines"])),
        nb.macro("leanRootTheorems", nb.fmt(root["theorems"])),
        nb.macro("leanTheoryFiles", nb.fmt(theory["files"])),
        nb.macro("leanTheoryLines", nb.fmt(theory["lines"])),
        nb.macro("leanTheoryTheorems", nb.fmt(theory["theorems"])),
        nb.macro("leanCaseFiles", nb.fmt(case["files"])),
        nb.macro("leanCaseLines", nb.fmt(case["lines"])),
        nb.macro("buildTimedModules", nb.fmt(build["timed_modules"])),
        nb.macro("buildHours", f"{build['sum_seconds'] / HOUR:.0f}"),
        nb.macro("buildMedianSeconds", nb.fmt(round(build["median_seconds"]))),
        nb.macro("buildLongestHours", f"{build['longest_seconds'] / HOUR:.1f}"),
        nb.macro("buildLongestModule", short(build["longest_module"]).replace("_", r"\_")),
        nb.macro("buildPeakGB", f"{peak['gb']:.1f}"),
        nb.macro("buildPeakModule", short(peak["module"]).replace("_", r"\_")),
    ]


def keycheck_macros() -> list[str]:
    kc = json.loads(KEYCHECK.read_text(encoding="utf-8"))
    assert kc["ref"] == nb.BASELINE, "keycheck.json is not from the baseline tag: rerun data/method/keycheck.py"
    rows = list(csv.DictReader(nb.io.StringIO(nb.baseline_text("instances.csv"))))
    # every case with a Lean name in instances.csv, and the cases verified with Johnson's sets (R156 F6)
    assert kc["cases"] == sum(1 for r in rows if r["lean"]) + kc["verified_johnson"] == kc["direct"] + kc["list"]
    assert kc["mismatches"] == len(kc["mismatch_list"])
    assert all(n > 0 for n in kc["controls_rejected"].values())
    return [
        nb.macro("keyCases", nb.fmt(kc["cases"])),
        nb.macro("keyDirect", nb.fmt(kc["direct"])),
        nb.macro("keyListed", nb.fmt(kc["list"])),
        nb.macro("keyLists", nb.fmt(kc["lists"])),
        nb.macro("keyTheorems", nb.fmt(kc["theorems"])),
        nb.macro("keyMismatches", nb.fmt(kc["mismatches"])),
    ]


def axiom_macros() -> list[str]:
    scan = AXIOM_SCAN.read_text(encoding="utf-8")
    mods, consts, thms = map(int, re.search(
        r"library modules loaded: (\d+); constants in them: (\d+) \((\d+) theorems\)", scan).groups())
    union = re.search(r"axioms in their union: \[([^\]]*)\]", scan).group(1).split(", ")
    assert sorted(union) == sorted(STANDARD_AXIOMS)
    assert "constants with axioms outside propext, Classical.choice, Quot.sound (incl. sorryAx): 0" in scan
    example = EXAMPLE_OUT.read_text(encoding="utf-8")
    line = re.search(rf"'{re.escape(EX_THEOREM)}' depends on axioms: \[([^\]]*)\]", example)
    assert line and sorted(line.group(1).split(", ")) == sorted(STANDARD_AXIOMS), "the example's axioms are not the three"
    instance = re.search(r"'n290' depends on axioms: \[([^\]]*)\]", example)  # the list theorem at the case's entry
    assert instance and sorted(instance.group(1).split(", ")) == sorted(STANDARD_AXIOMS)
    (nb.BUILD / "method-axioms.txt").write_text(line.group(0) + "\n", encoding="utf-8", newline="\n")
    return [
        nb.macro("axiomScanTag", AXIOM_SCAN_TAG),
        nb.macro("axiomScanModules", nb.fmt(mods)),
        nb.macro("axiomScanConstants", nb.fmt(consts)),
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
    """S1, S2, l-, l+ and the right side of `BoxOk` of Box.lean."""
    S1, S2 = floordiv(s - N * t0, q), floordiv(Q - 2 * t0 * s + N * t0 ** 2, q ** 2)
    lo, hi = -floordiv(c + t0, q), floordiv(c - t0, q)
    return S1, S2, lo, hi, (lo + hi) * S1 - N * lo * hi


def example_macros() -> list[str]:
    """Re-evaluates `ScCert.BoxKills` (BoxCheck.lean) on the worked case's entry, read from the Lean file at the tag."""
    rows = {r["id"]: r for r in csv.DictReader(nb.io.StringIO(nb.baseline_text("instances.csv")))}
    assert rows[EX_ID]["lean"] == EX_THEOREM
    text = nb.baseline_text(f"lean/{ROOT_MODULE}/{EX_MODULE.replace('.', '/')}.lean")
    assert "theorem part01_kills : ∀ x ∈ part01, x.2.BoxKills x.1 := by decide +kernel" in text
    body = text[text.index(f"def {EX_LIST} "):]
    entries = []
    for line in body.splitlines()[1:]:  # one entry per line; the last one closes the list with `]`
        entries.append(line.strip().removesuffix(",").removesuffix("]"))
        if line.endswith("]"):
            break
    assert all(e.startswith("(⟨") and e.endswith("⟩)") for e in entries)
    entry = next(e for e in entries if e.startswith(f"(⟨{int(EX_ID[1:])}, "))
    assert entry == "(⟨290, [3, 15], 37, 21⟩, ⟨2, 2, 1, [3, 3], 31⟩)", "the entry printed in method.tex changed"
    ms, ds = [list(map(int, g.split(", "))) for g in re.findall(r"\[([\d, ]*)\]", entry)]
    _, k, lam, p, j, i, s = [int(x) for x in re.findall(r"-?\d+", re.sub(r"\[[\d, ]*\]", "", entry))]
    v, N = math.prod(ms), math.prod(ds)
    c, q, Q = v // N, p ** j, k + lam * (v // N - 1)
    got = {"v": v, "k": k, "lam": lam, "n": k - lam, "s": s, "p": p, "j": j, "i": i, "N": N, "c": c, "q": q, "Q": Q}
    assert rows[EX_ID]["key"] == f"SDS({v},{k},{lam},[{','.join(map(str, ms))}])"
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
    times = {r["module"]: int(r["seconds"]) for r in csv.DictReader(TIMES.open(encoding="utf-8"), delimiter="\t")}
    return [nb.macro("certExRows", nb.fmt(len(entries))),
            nb.macro("certExSeconds", nb.fmt(times[f"{ROOT_MODULE}.{EX_MODULE}"]))]


def pin_macros() -> list[str]:
    toolchain = nb.baseline_text("../../lean-toolchain").strip()
    mathlib = re.search(r'name = "mathlib"[^\[]*?rev = "([^"]+)"', nb.baseline_text("../../lakefile.toml")).group(1)
    commit = subprocess.run(["git", "rev-parse", "--short", nb.BASELINE + "^{commit}"], cwd=nb.PROBLEM, check=True,
                            capture_output=True, encoding="utf-8").stdout.strip()
    return [nb.macro("leanVersion", toolchain.split(":")[1].removeprefix("v")),
            nb.macro("mathlibRev", mathlib.removeprefix("v")),
            nb.macro("baselineCommit", commit)]


def statement_listing() -> str:
    """The definitions `IsSDS` and `HasSDS` as Statement.lean has them at the baseline, without their doc comments."""
    text = nb.baseline_text(f"lean/{ROOT_MODULE}/Statement.lean")
    defs = re.findall(r"^def (?:IsSDS|HasSDS)\b.*?(?=\n\n)", text, re.S | re.M)
    assert len(defs) == 2 and defs[0].startswith("def IsSDS") and defs[1].startswith("def HasSDS"), defs
    assert max(len(line) for d in defs for line in d.splitlines()) <= 92, "a line too long for the listing"
    return "\n\n".join(defs) + "\n"


def main() -> None:
    nb.BUILD.mkdir(exist_ok=True)
    (nb.BUILD / "method-statement.lean").write_text(statement_listing(), encoding="utf-8", newline="\n")
    out = size_macros() + keycheck_macros() + axiom_macros() + example_macros() + pin_macros()
    (nb.BUILD / "method.tex").write_text("".join(out), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
