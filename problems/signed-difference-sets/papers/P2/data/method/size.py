"""A10a: the size of the Lean check at the git revision REF (default: the paper's baseline tag). Read-only: counts the
sources of that revision and reads the build logs in scratch/; builds nothing.

- files, bytes: the tracked `.lean` files under lean/; `root_*`: those in the import closure of the library root (what
  `lake build SignedDifferenceSets` checks); `case_*`: the root's case files (stats.is_row_module), the rest is `theory_*`.
- theorems: `theorem`/`lemma` declarations in the sources, comments stripped.
- build: per module the newest logged lake job time (stats.log_times); a lower bound, since not every module has a log.
- forbidden: occurrences of `sorry`, `admit`, `native_decide`, `+native`, `ofReduceBool` and `axiom` declarations in the
  root's sources, comments stripped (the trust rule; must be 0).
- peak memory: the largest per-module peak the problem's README lists at REF (measured when the module was built alone).

Run: python size.py [REF]. Writes size.json here; method.py reads it.
"""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import keycheck  # noqa: E402  (strip_comments, THEOREM, BASELINE_DEFAULT)
import stats  # noqa: E402

OUT = HERE / "size.json"
README_PEAK = re.compile(r"^lake build (\S+)\s+#\s*([\d.]+) GB", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|ofReduceBool)\b|\+native\b|^\s*(?:private |protected )?axiom\b", re.M)


def main() -> None:
    ref = sys.argv[1] if len(sys.argv) > 1 else keycheck.BASELINE_DEFAULT
    commit = stats.git("rev-parse", ref + "^{commit}").strip()
    files, by_sha = stats.imports_of(commit)
    imports, lines, theorems, forbidden = {}, {}, {}, {}
    for sha, raw in stats.blobs(list(by_sha)):
        n_lines = raw.count("\n")
        stripped = keycheck.strip_comments(raw)
        n_thm = len(keycheck.THEOREM.findall(stripped))
        n_bad = len(FORBIDDEN.findall(stripped))
        for mod in by_sha[sha]:
            imports[mod] = [i for i in stats.IMPORT.findall(raw) if i.startswith(stats.ROOT)]
            lines[mod], theorems[mod], forbidden[mod] = n_lines, n_thm, n_bad
    clo = stats.closure(imports)
    case = {m for m in clo if stats.is_row_module(m)}
    theory = clo - case

    def part(mods) -> dict:
        return {"files": len(mods), "bytes": sum(files[m][1] for m in mods), "lines": sum(lines[m] for m in mods),
                "theorems": sum(theorems[m] for m in mods)}

    best, _, _ = stats.log_times()
    cov = stats.coverage(clo, best, stats.last_change(commit))
    longest = cov["top"][0]
    peaks = [(float(gb), mod) for mod, gb in README_PEAK.findall(stats.git("show", f"{commit}:./README.md"))]
    peak_gb, peak_mod = max(peaks)
    assert peak_mod in clo, peak_mod
    out = {
        "ref": ref, "commit": commit,
        "all": part(set(files)), "root": part(clo), "case": part(case), "theory": part(theory),
        "build": {"timed_modules": cov["with_log_time"], "sum_seconds": cov["sum_seconds"],
                  "median_seconds": cov["median_seconds"], "excluded_artefact_times": len(cov["bogus_times"]),
                  "longest_module": longest[0], "longest_seconds": longest[1]},
        "forbidden_in_root": sum(forbidden[m] for m in clo),
        "peak": {"gb": peak_gb, "module": peak_mod, "source": "README.md at the revision"},
    }
    OUT.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
