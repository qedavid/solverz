"""R121: adds Masselot (2026-08-12) and Gokanakonda (2026-09-13) to data/existence/first_public.tsv.

A set of ours whose case either census answers with a set, at a date before the recorded first public record, gets that
source. Reads reviews/R121/tsv/{masselot,gokanakonda}-agree.tsv; rewrites first_public.tsv in its row order. Idempotent;
run from anywhere. The dates of the older sources are those of drafts/credit-fix-log.md and build/c7/first_public.py."""
import csv
from pathlib import Path

P2 = Path(__file__).resolve().parents[1]
PROBLEM = P2.parents[1]
FIRST_PUBLIC = P2 / "data" / "existence" / "first_public.tsv"
R121 = PROBLEM / "reviews" / "R121" / "tsv"
EXISTS = "exists"
# first public date of each source of a set; "ours" is our first push of a set row (2026-11-05 at the earliest)
DATE = {"masselot": "2026-08-12", "gokanakonda": "2026-09-13", "ours": "2026-11-05", "proofxiv-a": "2026-11-16",
        "johnson": "2026-11-25"}
NEW_SOURCES = {"masselot": R121 / "masselot-agree.tsv", "gokanakonda": R121 / "gokanakonda-agree.tsv"}


def read(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


rows = read(FIRST_PUBLIC)
ids = {r["id"] for r in rows}
theirs: dict[str, str] = {}
for source, path in NEW_SOURCES.items():
    for r in read(path):
        if r["their_status"] == EXISTS and r["our_status"] == EXISTS and r["id"] in ids:
            if r["id"] not in theirs or DATE[source] < DATE[theirs[r["id"]]]:
                theirs[r["id"]] = source
changed = 0
for r in rows:
    new = theirs.get(r["id"])
    if new and DATE[new] < DATE[r["first_public"]]:
        r["first_public"], changed = new, changed + 1
with FIRST_PUBLIC.open("w", encoding="utf-8", newline="\n") as f:
    f.write("id\tkey\tfirst_public\n")
    for r in rows:
        f.write(f"{r['id']}\t{r['key']}\t{r['first_public']}\n")
counts: dict[str, int] = {}
for r in rows:
    counts[r["first_public"]] = counts.get(r["first_public"], 0) + 1
print(f"changed {changed}; " + ", ".join(f"{k} {counts[k]}" for k in sorted(counts, key=DATE.get)))
