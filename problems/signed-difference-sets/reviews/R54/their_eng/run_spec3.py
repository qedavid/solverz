# run_spec.py <out.jsonl> <part> <parts> <list_sec> <join_sec> <hybrid_sec> [reason filter]: the join with spectral lists on the
# rows the join left undecided (join/results.tsv). Families (v, k, lam) are dealt to parts so that list caches are shared.
import sys, os, json, time, csv, zlib
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1'); os.environ.setdefault('MKL_NUM_THREADS', '1')
import join as J, spec3 as spec
HERE = os.path.dirname(os.path.abspath(__file__))
out, part, parts, ls, js, hy = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6])
filt = sys.argv[7] if len(sys.argv) > 7 else ''
rows = list(csv.DictReader(open(os.path.join(HERE, '..', '..', '..', 'library', 'coverage', 'join', 'results.tsv')), delimiter='\t'))
rows = [r for r in rows if r['status'] == 'undecided' and r['reason'] != filt]
def fam(key): return key.split(',[')[0]
rows = [r for r in rows if zlib.crc32(fam(r['key']).encode()) % parts == part]
import glob
prev = {}
for fn in sorted(glob.glob(os.path.join(HERE, 'p[12]_*.jsonl'))):
    for l in open(fn):
        try: d = json.loads(l)
        except Exception: continue
        if d['id'] not in prev or d['status'] != 'undecided': prev[d['id']] = d
def settled(d):
    if d['status'] != 'undecided': return True
    return not any('rank' in str(ch.get('cut', '')) for ch in d.get('channels', []))
rows = [r for r in rows if not (r['id'] in prev and settled(prev[r['id']]))]
spec.install(hybrid_sec=hy)
done = set()
if os.path.exists(out): done = {json.loads(l)['id'] for l in open(out) if l.strip()}
with open(out, 'a') as f:
    for r in rows:
        if r['id'] in done: continue
        inv, k, lam = J.parse_key(r['key'])
        t0 = time.time(); spec.STATS.clear()
        try:
            res = J.decide(inv, k, lam, caps=dict(list_sec=ls, join_sec=js, list_nodes=int(3_000_000 * max(1.0, ls / 10))), sym=True,
                           tag=os.path.basename(out) + '_' + r['id'])
        except Exception as e:
            res = dict(status='undecided', reason='engine error: ' + repr(e)[:300])
        res['id'] = r['id']; res['key'] = r['key']; res['wall'] = round(time.time() - t0, 2); res['old_reason'] = r['reason']
        res['contr_spec'] = dict(spec.STATS.get('contr', {}))
        f.write(json.dumps(res, default=str) + '\n'); f.flush()
