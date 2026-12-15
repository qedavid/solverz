# notan.py <out.jsonl> <step> <sec>: rows that A1 decided with Tan's normal forms, redone with channel lists that use no
# multiplier theorem at all (every solution of |psi(X)|^2 = n; spec4.FORCE_FULL). The verdict must not change.
import sys, os, json, time, glob
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import join as J, spec4 as spec
out, step, sec = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
spec.FORCE_FULL = True
spec.install(hybrid_sec=0.0)
dec = {}
for fn in sorted(glob.glob('p[12345]_*.jsonl')):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        if d['status'] != 'undecided': dec.setdefault(d['id'], d)
ids = sorted(dec, key=lambda i: int(i[1:]))[::step]
done = set()
if os.path.exists(out): done = {json.loads(l)['id'] for l in open(out) if l.strip()}
with open(out, 'a') as f:
    for rid in ids:
        if rid in done: continue
        d = dec[rid]; inv, k, lam = J.parse_key(d['key']); t0 = time.time()
        try: res = J.decide(inv, k, lam, caps=dict(list_sec=sec, join_sec=sec), sym=True, tag='notan_' + rid)
        except Exception as e: res = dict(status='undecided', reason='engine error: ' + repr(e)[:200])
        modes = sorted({str(ch.get('mode')) for ch in res.get('channels', [])})
        f.write(json.dumps(dict(id=rid, key=d['key'], want=d['status'], got=res['status'], reason=res['reason'], modes=modes, wall=round(time.time() - t0, 1))) + '\n'); f.flush()
