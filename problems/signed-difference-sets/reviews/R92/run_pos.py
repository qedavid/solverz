import sys, time; sys.path.insert(0, '.')
from flat3 import *
r = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]; lim = int(sys.argv[3])
for n in ns:
    t = time.time(); hit = []
    for s in range(3 ** r):
        order, sols = enumerate_flat(r, n, s, NORM=1, limit=lim)
        if sols: hit.append((s, len(sols)))
    print('r', r, 'n', n, 's mod 3^r with solutions (count capped at %d):' % lim, hit, 'time', round(time.time() - t, 1), flush=True)
