# run_gcd1.py <out.jsonl> <part> <parts> <sec> [rows file]: open rows with gcd(v, n) = 1. C9: a translate of D is fixed
# by M = cap <q> mod exp G (q | n). The spectral list with U trivial is then the list of every M-fixed SDS.
import sys, os, json, time, zlib
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import join as J, spec2 as spec
from check_set import check
HERE = os.path.dirname(os.path.abspath(__file__))
out, part, parts, sec = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
src = sys.argv[5] if len(sys.argv) > 5 else os.path.join(HERE, 'gcd1_rows.tsv')
rows = [l.rstrip('\n').split('\t') for l in open(src) if l.strip()]
rows = [r for r in rows if zlib.crc32(r[1].split(',[')[0].encode()) % parts == part]
done = set()
if os.path.exists(out): done = {json.loads(l)['id'] for l in open(out) if l.strip()}
caps = dict(J.CAPS, contr_cap=2000)
with open(out, 'a') as f:
    for r in rows:
        if r[0] in done: continue
        inv, k, lam = J.parse_key(r[1])
        t0 = time.time(); spec.STATS.clear()
        res = dict(id=r[0], key=r[1], status='undecided', reason='')
        try:
            row = J.Row(inv, k, lam)
            assert not row.P and row.nU == 1
            ok, L = spec.contraction_list_spec(row, time.time() + sec, caps, both_signs=False)
            res['spec'] = dict(spec.STATS.get('contr', {}))
            if ok and not L: res.update(status='none', reason='no M-fixed solution (C9 + spectral list)')
            elif L:
                c = L[0]
                Dg = row.to_G(np.array(c, dtype=np.int64).reshape(1, row.nV))
                digits = ''.join('+' if x == 1 else ('-' if x == -1 else '0') for x in Dg)
                good, why = check(k, lam, inv, digits)
                res.update(status='exists' if good else 'ERROR', reason='set found, independent check: ' + why, set=digits, count=len(L), complete=ok)
            else: res['reason'] = 'list cut: ' + str(res['spec'].get('cut'))
        except Exception as e:
            res['reason'] = 'engine error: ' + repr(e)[:300]
        res['wall'] = round(time.time() - t0, 2)
        f.write(json.dumps(res, default=str) + '\n'); f.flush()
