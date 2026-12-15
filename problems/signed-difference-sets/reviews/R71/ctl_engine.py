"""Checks 2/3b, engine only: transfer-a's comp_quot2.feasible on every exists/open row with square n >= 4, on every
maximal self-conjugate e of theirs (h >= 2, c <= 128), all e (no early stop). Each engine kill: HiGHS message kept and
re-decided by own exact DP. Broken-hypothesis control on exists rows: the same engine on NON-self-conjugate e
(own test), where it may kill real sets (shows the hypothesis is load-bearing)."""
import sys, math, json, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, r'F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-transfer-a')
import scipy.optimize as so
_orig = so.milp; LOG = []
def spy(*a, **kw):
    r = _orig(*a, **kw); LOG.append((int(r.status), r.message)); return r
import comp_quot2, milp_quot
comp_quot2.milp = spy
from rlib import rows, parse, selfconj, primes, lcm_all, divisors, quot_size, counts_feasible
out = open('ctl_engine.jsonl', 'w'); cnt = collections.Counter(); t0 = time.time()
def run(v, k, lam, c, s, m):
    LOG.clear(); f = comp_quot2.feasible(v, k, lam, c, s, m)
    return f, (LOG[-1] if LOG else (None, 'no allowed value'))
for r in rows():
    if r['status'] not in ('exists', 'open'): continue
    v, k, lam, g = parse(r['key']); n = k - lam
    if n < 4 or math.isqrt(n) ** 2 != n: continue
    m = math.isqrt(n); s = math.isqrt(k + lam * (v - 1)); ps = primes(m)
    rec = dict(id=r['id'], key=r['key'], status=r['status'], kills=[], tried=0, nonsc_kills=[])
    for e in milp_quot.rigid_divisors(g, n):
        h = quot_size(g, e); c = v // h
        if h < 2 or c > 128: continue
        assert all(selfconj(p, e) for p in ps), (r['id'], e)          # their filter agrees with mine
        rec['tried'] += 1; f, (st, msg) = run(v, k, lam, c, s, m)
        if st not in (0, 2, None): cnt['engine status ' + str(st)] += 1
        if not f:
            A = [w for w in range(-c, c + 1) if (h * w - s) % m == 0]
            own = counts_feasible(A, h, s, n + lam * c)[0] if len(A) * h * h <= 4 * 10 ** 6 else 'skip'
            rec['kills'].append(dict(e=e, h=h, c=c, status=st, msg=msg[:60], own=own))
    if r['status'] == 'exists':
        for e in divisors(lcm_all(g)):
            if e < 2 or all(selfconj(p, e) for p in ps): continue
            h = quot_size(g, e); c = v // h
            if h < 2 or c > 128: continue
            f, (st, msg) = run(v, k, lam, c, s, m)
            if not f: rec['nonsc_kills'].append(dict(e=e, h=h, c=c, status=st))
    cnt[(r['status'], 'tried' if rec['tried'] else 'not applicable', 'KILL' if rec['kills'] else 'pass')] += 1
    if rec['nonsc_kills']: cnt['exists rows killed with a non-sc e'] += 1
    out.write(json.dumps(rec) + '\n'); out.flush()
print(dict(cnt), 'time', round(time.time() - t0)); sys.stdout.flush()
