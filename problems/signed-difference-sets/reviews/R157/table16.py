"""R157: Table 16 (tab:state) recomputed from cases.tsv's claims and census columns (argv[1] = P2 folder)."""
import csv, sys
from collections import Counter
from pathlib import Path
P2 = Path(sys.argv[1])
cases = [r for r in csv.DictReader((P2 / "data/cases.tsv").open(encoding="utf-8"), delimiter="\t") if r["gordon_v2.0"] == "Open"]
SRC = ["masselot", "gokanakonda", "proofxiv-a", "proofxiv-b", "johnson", "4ndrxxs"]
for s in SRC:
    dec = []
    for r in cases:
        for c in r["claims"].split(";"):
            if c.startswith(s + ":") and c.split(":")[1] in ("exists", "none"):
                dec.append((r, c.split(":")[2]))
    cen = Counter(r["census"] for r, _ in dec)
    ev = Counter(e for _, e in dec)
    first = sum(r["first_public"] == s for r in cases if r["census"] == "ours")
    print(f"{s}: decides {len(dec)} settled {cen['ours']} verified {cen['johnson'] + cen['published']} "
          f"not settled {cen['not-settled']} first {first} evidence {dict(ev)}")
print("ours first", sum(r["first_public"] == "ours" for r in cases if r["census"] == "ours"))
