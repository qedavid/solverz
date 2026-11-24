import sys, time; sys.path.insert(0, '.')
from flat3 import *
for n, s in ((61, 40), (61, 41), (73, None)):
    t = time.time()
    ss = [s] if s is not None else list(range(81))
    found = []
    for s_ in ss:
        order, sols = enumerate_flat(4, n, s_, NORM=1, limit=1)
        if sols:
            F = values(order, sols[0], s_, 4); found.append(s_)
            vals = sorted(set(F.values()))
            print('n', n, 's', s_, 'found; values of F', vals, 'time', round(time.time() - t, 1), flush=True)
            break
    if not found: print('n', n, 'none for s in', ss if len(ss) < 5 else 'all', round(time.time() - t, 1), flush=True)
