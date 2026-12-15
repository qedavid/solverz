# run_out2.py <out.jsonl> <offset 0..2> <list_sec> <join_sec>: open rows with gcd(v, n) > 1 and V nontrivial that have NO admissible
# multiplier (outside the join's 2,036). Lists by the full solver (mode C), then the join.
import sys, os, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import join as J, spec4 as spec
out, cnt, ls, js = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
rows = [l.rstrip('\n').split('\t') for l in open('outside_rows.tsv') if l.strip()][40 + cnt::3]
spec.install(hybrid_sec=0.5)
done = set()
if os.path.exists(out): done = {json.loads(l)['id'] for l in open(out) if l.strip()}
with open(out, 'a') as f:
    for r in rows:
        if r[0] in done: continue
        inv, k, lam = J.parse_key(r[1]); t0 = time.time(); spec.STATS.clear()
        try: res = J.decide(inv, k, lam, caps=dict(list_sec=ls, join_sec=js), sym=True, tag='out_' + r[0])
        except Exception as e: res = dict(status='undecided', reason='engine error: ' + repr(e)[:300])
        res['id'] = r[0]; res['key'] = r[1]; res['wall'] = round(time.time() - t0, 2); res['old_reason'] = 'outside the 2,036'
        res['contr_spec'] = dict(spec.STATS.get('contr', {}))
        f.write(json.dumps(res, default=str) + '\n'); f.flush()
