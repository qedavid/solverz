"""theorem_a.py output -> R89 exh.rs input lines `id v k lam ms gens` (rows with skip dropped).
python to_exh.py groups.txt [ids] > rows_exh.txt"""
import re, sys

want = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else None
for line in open(sys.argv[1]):
    f = line.split()
    if f[2] == "skip" or (want and f[0] not in want):
        continue
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", f[1])
    print(f[0], m[1], m[2], m[3], m[4], f[-1])
