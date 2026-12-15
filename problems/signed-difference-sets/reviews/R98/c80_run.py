import sys; sys.path.insert(0, '.')
from c80_rows import c80_rows
from c80_join import search
import time
done = {}
for d in c80_rows():
    key = (tuple(d['us']), d['r'], d['q'], d['s0'])
    if key not in done:
        t0 = time.time(); res = []
        for sg in (1, -1):
            sols, nodes, sizes = search(d['us'], d['r'], d['q'], sg * d['s0'])
            res.append((sg, len(sols), nodes))
        done[key] = (res, round(time.time() - t0, 1), sizes)
        print(key, done[key], flush=True)
    print(d['id'], 'joins found:', sum(x[1] for x in done[key][0]), flush=True)
