"""Rerun the CURRENT structure engine (copy in eng_copy/, pj.decide as run_pj.py called it before 17:35: list 12 s, join 25 s)
on the H88 rows whose verdict came from the a_/b_ batches (run 16:5x-17:31 while pj.py and the gac binary were being edited).
Appends rerun_ab.jsonl."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, 'eng_copy'))
from rows import out as ROWS
import pj
OUT = os.path.join(HERE, 'rerun_ab.jsonl')
done = {json.loads(l)['id'] for l in open(OUT)} if os.path.exists(OUT) else set()
todo = sorted([o for o in ROWS if o['file'][:2] in ('a_', 'b_') and o['nU'] > 16], key=lambda o: o['nU'])
with open(OUT, 'a') as f:
    for o in todo:
        if o['id'] in done: continue
        inv, k, lam = pj.J.parse_key(o['key']); t0 = time.time()
        try: r = pj.decide(inv, k, lam, 12, 25, caps=dict(tag='rr'))
        except Exception as e: r = dict(status='error', reason=repr(e)[:200])
        f.write(json.dumps(dict(id=o['id'], key=o['key'], old=o['reason'], status=r.get('status'), reason=r.get('reason'),
                                pieces=r.get('pieces'), old_pieces=o['d'].get('pieces'), sizes=r.get('sizes'), old_sizes=o['d'].get('sizes'),
                                nodes=r.get('nodes'), wall=round(time.time() - t0, 1)), default=str) + '\n'); f.flush()
