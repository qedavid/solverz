"""Check 2/3b: transfer-a's comp_quot2.feasible over every exists and open row (their maximal e list, h >= 2, c <= 128),
every e (not stopping at the first kill). Each engine kill is re-decided by own exact DP (rlib.counts_feasible), with the
HiGHS message kept. An engine kill on an `exists` row is a false kill. Own DP also runs on every self-conjugate e
(all divisors) where small, to list kills the engine's maximal-e loop misses (not a soundness issue)."""
import sys, math, json, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, r'F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-transfer-a')
import scipy.optimize as so
_orig = so.milp; LOG = []
def spy(*a, **kw):
    r = _orig(*a, **kw); LOG.append((int(r.status), r.message)); return r
import comp_quot2, comp_quot, milp_quot
comp_quot2.milp = spy
from rlib import rows, parse, sc_divisors, quot_size, counts_feasible
out = open('ctl_rows.jsonl', 'w'); cnt = collections.Counter(); t0 = time.time()
for r in rows():
    if r['status'] not in ('exists', 'open'): continue
    v, k, lam, g = parse(r['key']); n = k - lam
    if n < 4 or math.isqrt(n) ** 2 != n: continue
    m = math.isqrt(n); s = math.isqrt(k + lam * (v - 1))
    cnt[r['status'] + ' square'] += 1
    rec = dict(id=r['id'], key=r['key'], status=r['status'], engine=[], own=[])
    for e in milp_quot.rigid_divisors(g, n):
        h = 1
        for a in g: h *= math.gcd(a, e)
        c = v // h
        if h < 2 or c > 128: continue
        LOG.clear(); f = comp_quot2.feasible(v, k, lam, c, s, m)
        x = dict(e=e, h=h, c=c, feasible=f, msg=LOG[-1][1] if LOG else 'no milp (no allowed value)')
        if not f:
            A = [w for w in range(-c, c + 1) if (h * w - s) % m == 0]
            x['own'] = counts_feasible(A, h, s, n + lam * c)[0] if len(A) * h * h <= 2 * 10 ** 6 else 'skip'
        rec['engine'].append(x)
    for e in sc_divisors(g, m):
        h = quot_size(g, e); c = v // h
        if h < 2: continue
        A = [w for w in range(-c, c + 1) if (h * w - s) % m == 0]
        if len(A) * h * h > 2 * 10 ** 6: rec['own'].append(dict(e=e, h=h, c=c, res='skip')); continue
        rec['own'].append(dict(e=e, h=h, c=c, res=counts_feasible(A, h, s, n + lam * c)[0]))
    ek = any(not x['feasible'] for x in rec['engine']); ok_ = any(y['res'] is False for y in rec['own'])
    cnt[(r['status'], 'engine kill' if ek else 'engine pass', 'own kill' if ok_ else 'own pass')] += 1
    out.write(json.dumps(rec) + '\n'); out.flush()
print(dict(cnt), 'time', round(time.time() - t0))
