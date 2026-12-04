# Look up the LMS p=2 family (n=4^t, lambda=2m, m | 4^t-1) in the local La Jolla difference set data (ds.json).
# The file is parsed as text by a regular expression (no json load, nothing executed from the data folder).
import re, sys, math
from collections import defaultdict

DS_JSON = sys.argv[1]
T_MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
REC = re.compile(r'"DS\((\d+),(\d+),(\d+),\[([\d, ]+)\]\)":\s*\{\s*"status":\s*"(\w+)"(?:,\s*"comment":\s*"([^"]*)")?')

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

text = open(DS_JSON, encoding='utf-8').read()
recs = defaultdict(list)
status_count = defaultdict(int)
for mt in REC.finditer(text):
    v, k, lam = int(mt.group(1)), int(mt.group(2)), int(mt.group(3))
    recs[(v, k, lam)].append((mt.group(4).replace(' ', ''), mt.group(5), mt.group(6)))
    status_count[mt.group(5)] += 1
del text
print("records parsed:", sum(len(x) for x in recs.values()), dict(status_count))

for t in range(2, T_MAX + 1):
    n = 4**t
    for m in divisors(n - 1):
        if (n * (n - 1)) % (4 * m): continue
        w = n * (n - 1) // (4 * m) + n + m
        v, k, lam = 2 * w, n + 2 * m, 2 * m
        assert lam * (v - 1) == k * (k - 1)
        kk, ll = (k, lam) if 2 * k <= v else (v - k, v - 2 * k + lam)
        tag = f"t={t} m={m}: ({v},{k},{lam})" + ("" if kk == k else f" listed as complement ({v},{kk},{ll})")
        if v >= 100000:
            print(tag, "-> v >= 100000, outside the data"); continue
        hits = recs.get((v, kk, ll))
        if not hits:
            print(tag, "-> NOT IN DATA"); continue
        print(tag)
        for (g, st, cm) in hits:
            print(f"      group [{g}]: status={st}; comment={cm}")
