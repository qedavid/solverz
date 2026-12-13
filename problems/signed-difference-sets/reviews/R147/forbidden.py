"""R147: occurrences of sorry, admit, native_decide, +native, ofReduceBool and axiom declarations (comments stripped)
in the tracked Lean sources at the baseline tag and at HEAD, inside and outside the root's import closure.

Run from the problem folder: python reviews/R147/forbidden.py > reviews/R147/forbidden.out
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "papers" / "P2" / "data" / "method"))
import keycheck  # noqa: E402
import size  # noqa: E402
import stats  # noqa: E402

for ref in ("signed-difference-sets/p2-baseline-6", "HEAD"):
    commit = stats.git("rev-parse", ref + "^{commit}").strip()
    files, by_sha = stats.imports_of(commit)
    imports, bad = {}, {}
    for sha, raw in stats.blobs(list(by_sha)):
        hits = size.FORBIDDEN.findall(keycheck.strip_comments(raw))
        for mod in by_sha[sha]:
            imports[mod] = [i for i in stats.IMPORT.findall(raw) if i.startswith(stats.ROOT)]
            bad[mod] = hits
    clo = stats.closure(imports)
    inside = {m: b for m, b in bad.items() if b and m in clo}
    outside = {m: b for m, b in bad.items() if b and m not in clo}
    print(f"{ref}: files {len(files)}, root closure {len(clo)}; with forbidden tokens: in root {len(inside)}, "
          f"outside {len(outside)}")
    for m, b in sorted(outside.items())[:15]:
        print("   outside:", m, sorted(set(b)))
