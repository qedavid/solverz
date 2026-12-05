# cyc.py: A3, the full spectral decision. D on an abelian group G is fixed by its character values; each value is one of
# the finitely many alpha in Z[zeta_m] with alpha conj(alpha) = n (full_solutions: no multiplier theorem). A depth-first
# search over the classes of characters (by order), with integrality at every cyclic quotient, lists every SDS.
# Meant for cyclic G (the cyclic quotients are then all quotients). Usage: cyc.py <out.jsonl> <rows.tsv> <sec> [part parts]
import sys, os, json, time, math, zlib
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import join as J, spec4 as spec
from check_set import check

def make_row_all(inv, k, lam):
    orig = J.prime_factors
    J.prime_factors = lambda x: []          # Row.__init__ only: U trivial, V = G
    try: row = J.Row(inv, k, lam)
    finally: J.prime_factors = orig
    return row

def decide_all(inv, k, lam, sec, cap=200000):
    row = make_row_all(inv, k, lam)
    n, v = k - lam, row.v
    res = dict(status='undecided', reason='')
    s2 = n + lam * v
    s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2: return dict(status='none', reason='n + lam v is not a square')
    st = {}
    orbs = [np.array([h]) for h in range(row.nV)]
    try:
        norm = None
        if len(inv) == 1:                   # cyclic: fix the translation at the classes of order p^a || v
            pp = {J.part(v, [p]) for p in J.prime_factors(v)}
            norm = lambda c: c['w'] in pp
        out = spec.spectral_setup(row, 1, orbs, 1, n, k, [s], time.time() + sec, st, cap, norm)
    except J.Cut as e:
        res['reason'] = 'cut: ' + str(e); res['spec'] = {a: b for a, b in st.items() if a != 'full'}; return res
    res['spec'] = {a: b for a, b in st.items() if a != 'full'}
    good = [X[:, 0] for X in out if spec.exact_ok(row, 1, X, n, lam)]
    res['count'] = len(good)
    if not good: res.update(status='none', reason='no D with the right character values (full spectral decision)')
    else:
        Dg = row.to_G(np.array(good[0], dtype=np.int64).reshape(1, row.nV))
        digits = ''.join('+' if x == 1 else ('-' if x == -1 else '0') for x in Dg)
        ok, why = check(k, lam, inv, digits)
        res.update(status='exists' if ok else 'ERROR', reason='set found; independent check: ' + why, set=digits)
    return res

if __name__ == '__main__':
    out, src, sec = sys.argv[1], sys.argv[2], float(sys.argv[3])
    part, parts = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    rows = [l.rstrip('\n').split('\t') for l in open(src) if l.strip()]
    rows = [r for i, r in enumerate(rows) if i % parts == part]
    done = set()
    if os.path.exists(out): done = {json.loads(l)['id'] for l in open(out) if l.strip()}
    with open(out, 'a') as f:
        for r in rows:
            if r[0] in done: continue
            inv, k, lam = J.parse_key(r[1]); t0 = time.time()
            try: res = decide_all(inv, k, lam, sec)
            except Exception as e: res = dict(status='undecided', reason='engine error: ' + repr(e)[:300])
            res.update(id=r[0], key=r[1], wall=round(time.time() - t0, 2))
            f.write(json.dumps(res, default=str) + '\n'); f.flush()
