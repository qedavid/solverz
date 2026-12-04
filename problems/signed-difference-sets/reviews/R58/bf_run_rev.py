"""bf_join.py on positive controls, then every H88 row with |U| <= 16; appends bf_out.jsonl (resumable)."""
import sys, os, json, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import out as ROWS
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, 'bf_out_rev.jsonl')
ctl = [('N26369', 'SDS(315,187,43,[3,105])'), ('N16295', 'SDS(252,80,16,[2,126])'), ('N3009', 'SDS(120,72,8,[2,2,30])'),
       ('N10557', 'SDS(208,108,8,[208])'), ('N1190', 'SDS(80,50,14,[4,20])')]
todo = [(i, k, 'control-exists') for i, k in ctl] + [(o['id'], o['key'], o['rule']) for o in sorted(ROWS, key=lambda o: (o['nU'], o['id'])) if o['nU'] <= 16]
done = {json.loads(l)['id'] for l in open(OUT)} if os.path.exists(OUT) else set()
for i, k, tag in reversed(todo):
    if i in done or i in {json.loads(l)['id'] for l in open(os.path.join(HERE, 'bf_out.jsonl'))}: continue
    try:
        r = subprocess.run([sys.executable, os.path.join(HERE, 'bf_join.py'), k, '30', '600'], capture_output=True, text=True, timeout=1500, creationflags=0x4000)
        d = json.loads(r.stdout.strip().splitlines()[-1]) if r.stdout.strip() else dict(error=r.stderr[-300:])
    except Exception as e: d = dict(error=repr(e)[:200])
    d['id'] = i; d['tag'] = tag
    with open(OUT, 'a') as f: f.write(json.dumps(d, default=str) + '\n')
