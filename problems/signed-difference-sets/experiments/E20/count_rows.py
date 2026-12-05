"""Row counts per target and status, from the rows.tsv files the scan ran on (written when E20 was recorded).
python count_rows.py <target>=<rows.tsv> ... > row_counts.tsv"""
import collections
import sys

STATUSES = ("exists", "open", "none")

print("target\t" + "\t".join(STATUSES))
for arg in sys.argv[1:]:
    target, path = arg.split("=", 1)
    c = collections.Counter(line.rstrip("\r\n").split("\t")[2] for line in open(path, encoding="utf-8")
                            if line.strip() and not line.startswith("id\t"))
    assert set(c) <= set(STATUSES), c
    print(target + "\t" + "\t".join(str(c[s]) for s in STATUSES))
