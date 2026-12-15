"""Every `exists` row of instances.csv (worktree): on each componentwise quotient H with gcd(|H|, n) = 1 compute my M+_H;
the extended Mann test with M+_H must never declare the row dead.  Writes one line per (row, H) with M+ > M0 or dead."""
import sys, os, re, csv, math, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mfi import mf_group, mann_dead
WT = "problems/signed-difference-sets/instances.csv"
out = open(sys.argv[1], 'w'); st = dict(rows=0, cases=0, larger=0, dead=0, skipped=0)
for r in csv.DictReader(open(WT, encoding='utf-8')):
    if r['status'] != 'exists': continue
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3])
    f = [int(x) for x in m[4].split(',')]; n = k - lam; st['rows'] += 1
    if n <= 1 or math.isqrt(n + lam * v) ** 2 != n + lam * v: st['skipped'] += 1; continue
    seen = set()
    for hs in itertools.product(*[[d for d in range(1, a + 1) if a % d == 0] for a in f]):
        fH = tuple(h for h in hs if h > 1); key = tuple(sorted(fH))
        if not fH or key in seen or math.gcd(math.prod(fH), n) != 1 or math.prod(fH) > 600: continue
        seen.add(key); t0 = time.time()
        M0, Mp, notes, opens, G = mf_group(v, k, lam, list(fH), cap=100_000)
        dead = mann_dead(n, Mp, G.ex); st['cases'] += 1; st['larger'] += len(Mp) > len(M0); st['dead'] += bool(dead)
        if len(Mp) > len(M0) or dead:
            out.write(f"{r['id']}\t{r['key']}\tH={list(fH)}\t|M0|={len(M0)}\t|M+|={len(Mp)}\tdead={dead[:2]}\t{'; '.join(notes)}\t{time.time() - t0:.0f}s\n"); out.flush()
out.write(f"#STATS {st}\n"); print(st)
