# nc.py <out.jsonl> <rows.tsv> <sec> [part parts]: A3 on any abelian group (spec5.spectral_all).
import sys, os, json, time, math
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import join as J, spec4 as S4, spec6 as spec5
from cyc2 import make_row_all
from check_set import check
def decide_nc(inv, k, lam, sec, first_only=True):
    row = make_row_all(inv, k, lam)
    n, v = k - lam, row.v
    res = dict(status='undecided', reason='')
    s2 = n + lam * v
    s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2: return dict(status='none', reason='n + lam v is not a square')
    st = {}
    try: out = spec5.spectral_all(row, n, k, s, time.time() + sec, st, first_only)
    except J.Cut as e:
        res['reason'] = 'cut: ' + str(e); res['spec'] = {a: b for a, b in st.items() if a != 'full'}; return res
    res['spec'] = {a: b for a, b in st.items() if a != 'full'}
    res['count'] = len(out)
    if not out: res.update(status='none', reason='no D with the right character values (full spectral decision, all quotients)')
    else:
        Dg = row.to_G(np.array(out[0], dtype=np.int64).reshape(1, row.nV))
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
            try: res = decide_nc(inv, k, lam, sec)
            except Exception as e: res = dict(status='undecided', reason='engine error: ' + repr(e)[:300])
            res.update(id=r[0], key=r[1], wall=round(time.time() - t0, 2))
            f.write(json.dumps(res, default=str) + '\n'); f.flush()
