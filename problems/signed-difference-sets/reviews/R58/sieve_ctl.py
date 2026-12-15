"""Sieve-only control (pj4.decide with skip_full, list 20 s, join 90 s) on rows with a set and large U: must not say none."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'eng_copy'))
import pj4
OUT = os.path.join(HERE, 'sieve_ctl.jsonl')
for a in sys.argv[1:]:
    rid, key = a.split('=')
    inv, k, lam = pj4.J.parse_key(key); t0 = time.time()
    try: r = pj4.decide(inv, k, lam, 20, 90, caps=dict(tag='sc', skip_full=True))
    except Exception as e: r = dict(status='error', reason=repr(e)[:200])
    with open(OUT, 'a') as f: f.write(json.dumps(dict(id=rid, key=key, status=r.get('status'), reason=(r.get('reason') or '')[:140],
                                       tables=r.get('tables'), lists=r.get('lists'), wall=round(time.time() - t0, 1)), default=str) + '\n')
