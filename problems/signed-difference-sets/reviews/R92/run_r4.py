import sys, time; sys.path.insert(0, '.')
from flat3 import *
r = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]
for n in ns:
    t = time.time(); tot = 0
    for s in range(3 ** r):
        order, sols = enumerate_flat(r, n, s, NORM=1)
        tot += len(sols)
        if sols: print('r', r, 'n', n, 's', s, 'solutions', len(sols), flush=True)
    print('r', r, 'n', n, 'total normalised solutions over all s mod 3^r:', tot, 'time', round(time.time() - t, 1), flush=True)
