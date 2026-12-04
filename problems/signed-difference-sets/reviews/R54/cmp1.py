# cmp1.py M:n ...: my exact list against the target engine's list, one pair at a time (prints, no file output)
import sys, time, json
import xeng as X
from their_list import their
for arg in sys.argv[1:]:
    M, n = map(int, arg.split(':'))
    st = X.Stats(); t0 = time.time()
    mine = X.full_list(M, n, st); t1 = time.time() - t0
    L, status, tst, wall = their(M, n)
    print(M, n, 'mine', len(mine), round(t1, 1), 'their', status, None if L is None else len(L), wall, 'EQUAL' if L == mine else 'DIFF', dict(st), flush=True)
