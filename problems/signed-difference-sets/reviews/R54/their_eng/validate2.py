# validate.py <out> <from> <step>: spectral lists against join.py's enumeration on decided rows of the join's results.tsv
import sys, csv, time, json, os
import numpy as np
import join as J, spec2 as spec
from test1 import cmp_row
HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(os.path.join(HERE, '..', '..', '..', 'library', 'coverage', 'join', 'results.tsv')), delimiter='\t'))
rows = [r for r in rows if r['status'] in ('none', 'exists')]
out, a, step = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
sec = float(sys.argv[4]) if len(sys.argv) > 4 else 15
with open(out, 'a') as f:
    for r in rows[a::step]:
        inv, k, lam = J.parse_key(r['key'])
        try: res = cmp_row(inv, k, lam, sec)
        except Exception as e: res = [('ERROR', repr(e)[:300])]
        f.write(json.dumps(dict(id=r['id'], key=r['key'], res=res), default=str) + '\n'); f.flush()
