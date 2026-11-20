"""Own exact version of the rule over the table: every exists/open row with n = m^2 >= 4, every e >= 2 dividing exp G
with every prime of m self-conjugate mod e (own test, all e, no fibre cap), sigma = +s (W -> -W covers -s): allowed
W in [-c, c] with h W = s mod m; exact DP for sum n = h, sum W n = s, sum W^2 n = n + lam c. Kill => none.
Control: no exists row may be killed. Skips instances whose DP estimate exceeds CAP (recorded)."""
import sys, math, json, collections, time
from rlib import rows, parse, sc_divisors, quot_size, counts_feasible
CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 3 * 10 ** 7
out = open('own_all.jsonl', 'w'); cnt = collections.Counter(); t0 = time.time()
for r in rows():
    if r['status'] not in ('exists', 'open'): continue
    v, k, lam, g = parse(r['key']); n = k - lam
    if n < 4 or math.isqrt(n) ** 2 != n: continue
    m = math.isqrt(n); s = math.isqrt(k + lam * (v - 1))
    rec = dict(id=r['id'], key=r['key'], status=r['status'], kills=[], skips=[], tried=0)
    for e in sc_divisors(g, m):
        h = quot_size(g, e); c = v // h
        if h < 2: continue
        A = [w for w in range(-c, c + 1) if (h * w - s) % m == 0]
        if not A: rec['kills'].append(dict(e=e, h=h, c=c, why='no allowed value')); continue
        L = (A[-1] - A[0]) // (A[1] - A[0]) if len(A) > 1 else 0
        est = len(A) * h * (h * L + 1)
        if est > CAP: rec['skips'].append(dict(e=e, h=h, c=c, est=est)); continue
        rec['tried'] += 1
        if not counts_feasible(A, h, s, n + lam * c)[0]: rec['kills'].append(dict(e=e, h=h, c=c, why='dp'))
    cnt[(r['status'], 'KILL' if rec['kills'] else ('pass' if rec['tried'] else 'nothing tried'), 'skips' if rec['skips'] else '')] += 1
    out.write(json.dumps(rec) + '\n'); out.flush()
print(dict(cnt), 'time', round(time.time() - t0)); sys.stdout.flush()
