"""Match paper A's 61 decided cases against instances.csv (our status, evidence, Solution)."""
import csv, sys
from pathlib import Path
PROB = Path(sys.argv[1])
inst = {r["key"]: r for r in csv.DictReader(open(PROB / "instances.csv", encoding="utf-8"))}
E = "exists"; N = "none"
CASES = [  # (tier, claim in paper A, v, k, lam, factors, their verdict)
    ("d Thm3.1 Lean", 9, 8, 1, [3, 3], N),
    ("a Thm4.1 Lean", 25, 12, 1, [5, 5], E), ("a", 27, 10, 1, [3, 9], E), ("a", 27, 14, 5, [3, 9], E),
    *[("a", 32, 20, 4, g, E) for g in ([2, 2, 2, 2, 2], [2, 2, 2, 4], [2, 2, 8], [2, 4, 4], [2, 16], [4, 8])],
    *[("a", 32, 28, 12, g, E) for g in ([2, 4, 4], [4, 8])],
    ("a", 36, 11, 2, [3, 12], E),
    *[("a", 48, 24, 8, g, E) for g in ([2, 2, 2, 6], [2, 2, 12], [4, 12])],
    *[("a", 48, 32, 16, g, E) for g in ([2, 2, 2, 6], [2, 2, 12], [4, 12])],
    ("a", 54, 46, 10, [3, 3, 6], E),
    *[("a", 64, 18, 2, g, E) for g in ([2] * 6, [2, 2, 2, 2, 4], [2, 2, 2, 8], [2, 2, 4, 4], [2, 4, 8], [4, 4, 4], [8, 8])],
    *[("b Prop4.5 Lean", 64, 22, 6, g, E) for g in ([2, 2, 2, 2, 4], [2, 2, 2, 8], [2, 4, 8], [4, 4, 4], [4, 16])],
    *[("b Prop4.5 Lean", 64, 46, 30, g, E) for g in ([2, 2, 2, 2, 4], [2, 2, 2, 8], [2, 2, 4, 4], [2, 4, 8], [4, 4, 4], [8, 8])],
    ("c Prop4.6 Lean", 27, 14, 5, [3, 3, 3], E), ("c", 27, 17, 8, [3, 3, 3], E), ("c", 27, 10, 1, [3, 3, 3], E),
    ("c", 36, 11, 2, [6, 6], E), ("c", 64, 22, 6, [2] * 6, E), ("c", 64, 22, 6, [2, 2, 4, 4], E), ("c", 64, 22, 6, [8, 8], E),
    ("c", 64, 46, 30, [2] * 6, E),
    ("e Prop5.2 C-only", 20, 11, 2, [2, 10], N), ("e", 20, 17, 8, [2, 10], N), ("e", 24, 18, 2, [2, 12], N), ("e", 24, 18, 2, [2, 2, 6], N),
    *[("e", 27, k, l, g, N) for (k, l) in ((17, 4), (22, 3), (22, 9)) for g in ([3, 3, 3], [3, 9])],
    ("e", 27, 17, 8, [27], N), ("e Prop5.1 parity", 27, 25, 16, [27], N), ("e Prop5.1 parity", 27, 25, 16, [3, 9], N),
    ("e", 28, 13, 4, [2, 14], N), ("e", 28, 19, 10, [2, 14], N), ("e", 28, 27, 2, [2, 14], N),
]
out = PROB / "scratch/r-proofxiv/claude_cases.tsv"
with out.open("w", encoding="utf-8", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["tier", "key", "theirs", "id", "gordon_v12", "ours", "agree", "evidence", "lean", "solution"])
    for tier, v, k, l, g, verdict in CASES:
        key = f"SDS({v},{k},{l},[{','.join(map(str, g))}])"
        r = inst.get(key)
        if r is None:
            w.writerow([tier, key, verdict, "MISSING"]); print("MISSING", key); continue
        agree = "open-ours" if r["status"] == "open" else ("yes" if r["status"] == verdict else "CONFLICT")
        w.writerow([tier, key, verdict, r["id"], r["source"], r["status"], agree, r["evidence"], r["lean"], r["solution"]])
print(len(CASES), "cases written to", out)
