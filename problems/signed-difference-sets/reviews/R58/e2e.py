"""End-to-end control: pj4.decide (the round's final pipeline, list 12 s, join 30 s) on rows with a known set; must not say none."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'eng_copy'))
import pj4
OUT = os.path.join(HERE, 'e2e_out.jsonl')
for a in sys.argv[1:]:
    rid, key = a.split('=')
    inv, k, lam = pj4.J.parse_key(key); t0 = time.time()
    try: r = pj4.decide(inv, k, lam, 12, 30, caps=dict(tag='e2e'))
    except Exception as e: r = dict(status='error', reason=repr(e)[:200])
    with open(OUT, 'a') as f: f.write(json.dumps(dict(id=rid, key=key, status=r.get('status'), reason=(r.get('reason') or '')[:120], wall=round(time.time() - t0, 1))) + '\n')
