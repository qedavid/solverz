"""H96: which instances.csv rows (worktree) fall under the index-q reduction; list every `exists` one."""
import csv, re, math, sys, os
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from q2check import primes
from ctl_objects import mgroup_units
CSV = r"problems/signed-difference-sets/instances.csv"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
cnt = Counter(); ex = []
for r in csv.DictReader(open(CSV, encoding='utf-8')):
    m = KEY.match(r['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3]); inv = [int(x) for x in m[4].split(',')]
    n = k - lam
    if n <= 0 or math.gcd(v, n) != 1: continue
    e = math.lcm(*inv); hit = []
    for q in primes(e):
        a = 0
        while e % q ** (a + 1) == 0: a += 1
        if a < 2 or sum(1 for x in inv if x % q ** a == 0) != 1: continue
        M = mgroup_units(e, n)
        if any(t % (e // q) == 1 and t % e != 1 for t in M): hit.append(q)
    if hit:
        cnt[r['status']] += 1
        if r['status'] == 'exists': ex.append((r['id'], r['key'], r['evidence'], hit))
print(cnt)
for x in ex: print(x)
