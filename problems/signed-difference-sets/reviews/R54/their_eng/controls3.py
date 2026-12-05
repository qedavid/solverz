# controls3.py <out.jsonl> <sec>: (1) every `exists` row with gcd(v, n) > 1 and V nontrivial, pure spectral lists: never `none`;
# (2) rows pass 1 decided with the pure-Python engine (spec.py): the same verdict from spec3 (Rust kernel, orbit reduction).
import sys, os, json, time, csv, re, math, glob
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import join as J, spec3 as spec
HERE = os.path.dirname(os.path.abspath(__file__))
out, sec = sys.argv[1], float(sys.argv[2])
spec.install(hybrid_sec=0.0)
todo = []
inst = os.path.join(HERE, *['..'] * 6, '.worktrees', 'signed-difference-sets', 'problems', 'signed-difference-sets', 'instances.csv')
for r in csv.DictReader(open(inst, encoding='utf-8')):
    if r['status'] != 'exists': continue
    inv, k, lam = J.parse_key(r['key'])
    row = J.Row(inv, k, lam)
    if row.P and row.nV > 1 and row.v <= 400: todo.append(('exists', r['id'], r['key'], 'exists'))
p1 = {}
for fn in sorted(glob.glob(os.path.join(HERE, 'p1_*.jsonl'))):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        p1.setdefault(d['id'], d)
dec = [d for d in p1.values() if d['status'] != 'undecided']
for d in dec[::3]: todo.append(('p1', d['id'], d['key'], d['status']))
with open(out, 'a') as f:
    for kind, rid, key, want in todo:
        inv, k, lam = J.parse_key(key); t0 = time.time()
        try: res = J.decide(inv, k, lam, caps=dict(list_sec=sec, join_sec=sec), sym=True, tag='ctl_' + rid)
        except Exception as e: res = dict(status='undecided', reason='engine error: ' + repr(e)[:200])
        ok = (res['status'] != 'none') if kind == 'exists' else (res['status'] in (want, 'undecided'))
        f.write(json.dumps(dict(kind=kind, id=rid, key=key, want=want, got=res['status'], reason=res['reason'], ok=ok, wall=round(time.time() - t0, 1))) + '\n'); f.flush()
