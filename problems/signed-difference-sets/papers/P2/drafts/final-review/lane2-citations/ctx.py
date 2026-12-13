"""Lane 2: print the context of every citation of one or more keys.

Usage: python ctx.py <P2 folder> <cites.tsv> <key> [<key> ...]
For each citation: file:line, the note, and the source lines line-1 .. line+1 (so the whole sentence is visible).
"""
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p2, tsv, keys = Path(sys.argv[1]), sys.argv[2], set(sys.argv[3:])
cache = {}
for row in open(tsv, encoding="utf-8"):
    f, i, k, note, _ = row.rstrip("\n").split("\t")
    if k not in keys:
        continue
    i = int(i)
    lines = cache.setdefault(f, (p2 / f).read_text(encoding="utf-8").splitlines())
    print(f"--- {k} {f}:{i} [{note}]")
    for j in range(max(1, i - 1), min(len(lines), i + 1) + 1):
        print(f"{j:5d}  {lines[j - 1]}")
