"""R157: sum of Table 13's 'Settled by proof' column (build/reach.tex), and the per-criterion counts from cases.tsv
(argv[1] = P2 folder)."""
import csv, re, sys
from collections import Counter
from pathlib import Path
P2 = Path(sys.argv[1])
tot, rows = 0, 0
for line in (P2 / "build/reach.tex").read_text(encoding="utf-8").splitlines():
    if "tabularnewline" not in line: continue
    cells = [c.strip() for c in line.split("&")]
    if len(cells) < 5: continue
    c = cells[2].replace("{,}", "")
    c = re.sub(r"\textsuperscript\{[^}]*\}", "", c)
    if re.fullmatch(r"\d+", c):
        tot += int(c); rows += 1
print("criterion rows with a settled-by-proof count:", rows, "sum:", tot)
cases = list(csv.DictReader((P2 / "data/cases.tsv").open(encoding="utf-8"), delimiter="\t"))
ours = [r for r in cases if r["census"] == "ours"]
print("settled here:", len(ours), "with a sieve_criterion:", sum(bool(r["sieve_criterion"]) for r in ours),
      "by status:", Counter((r["status"], bool(r["sieve_criterion"])) for r in ours))
