# list the first entries of the La Jolla data carrying a given comment (text scan only)
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
want = sys.argv[2]; limit = int(sys.argv[3])
REC = re.compile(r'"DS\((\d+),(\d+),(\d+),\[([\d, ]+)\]\)":\s*\{\s*"status":\s*"(\w+)"(?:,\s*"comment":\s*"([^"]*)")?')
c = 0
for mt in REC.finditer(text):
    if (mt.group(6) or "") == want:
        v, k, lam = int(mt.group(1)), int(mt.group(2)), int(mt.group(3))
        print(f"({v},{k},{lam}) n={k-lam} G=[{mt.group(4)}] {mt.group(5)}")
        c += 1
        if c >= limit: break
