# ncr.py <out.jsonl> <rows.tsv> <seeds> <sec per seed> [part parts]: randomised restarts of A3's search (candidate order
# shuffled, first set wins). Finds sets only; an exhausted time cap says nothing.
import sys, os, json, time, math
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import join as J, spec4 as S4, spec6
spec6.SDFS = os.path.join(S4.HERE, 'sdfs2.exe')
from cyc2 import make_row_all
from check_set import check
out, src, seeds, sec = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
part, parts = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
rows = [l.rstrip('\n').split('\t') for l in open(src) if l.strip()]
rows = [r for i, r in enumerate(rows) if i % parts == part]
done = set()
if os.path.exists(out): done = {json.loads(l)['id'] for l in open(out) if l.strip()}
with open(out, 'a') as f:
    for r in rows:
        if r[0] in done: continue
        inv, k, lam = J.parse_key(r[1]); t0 = time.time()
        row = make_row_all(inv, k, lam); n = k - lam
        s = math.isqrt(n + lam * row.v)
        res = dict(id=r[0], key=r[1], status='undecided', reason='no set in %d restarts of %g s' % (seeds, sec))
        for seed in range(1, seeds + 1):
            os.environ['SDFS_SEED'] = str(seed * 7919 + 13)
            st = {}
            try: sols = spec6.spectral_all(row, n, k, s, time.time() + sec, st, True)
            except J.Cut: continue
            except Exception as e: res['reason'] = 'engine error: ' + repr(e)[:200]; break
            if sols:
                Dg = row.to_G(np.array(sols[0], dtype=np.int64).reshape(1, row.nV))
                digits = ''.join('+' if x == 1 else ('-' if x == -1 else '0') for x in Dg)
                ok, why = check(k, lam, inv, digits)
                res.update(status='exists' if ok else 'ERROR', reason='set found (seed %d); independent check: %s' % (seed, why), set=digits)
                break
            else:
                res.update(status='none', reason='no D with the right character values (search complete, seed %d)' % seed); break
        res['wall'] = round(time.time() - t0, 2)
        f.write(json.dumps(res, default=str) + '\n'); f.flush()
