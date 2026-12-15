"""Run inject.py on every sibling set (sibs.py) and on extra ids given on the command line; appends inject_out.jsonl."""
import sys, os, json, subprocess, re
HERE = os.path.dirname(os.path.abspath(__file__))
S = os.path.join(HERE, '../../../ideator/2026-11-15-structure/sets.tsv')
sets = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(S, encoding='utf-8')}
ids = sys.argv[1].split(',')
out = os.path.join(HERE, 'inject_out.jsonl')
done = {json.loads(l)['id'] for l in open(out)} if os.path.exists(out) else set()
for i in ids:
    if i in done or i not in sets: continue
    _, key, dig = sets[i][:3]
    try:
        r = subprocess.run([sys.executable, os.path.join(HERE, 'inject.py'), key, dig, '30'], capture_output=True, text=True, timeout=900, creationflags=0x4000)
        d = json.loads(r.stdout.strip().splitlines()[-1]) if r.stdout.strip() else dict(error=r.stderr[-300:])
    except Exception as e: d = dict(error=repr(e)[:200])
    d['id'] = i
    with open(out, 'a') as f: f.write(json.dumps(d, default=str) + '\n')
