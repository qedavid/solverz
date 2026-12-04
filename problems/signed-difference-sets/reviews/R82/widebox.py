"""Robustness: the self-conjugate dead triples at p = 3 with the wide box |l_j| <= 3 and X X* = 9 n' (no use of
Ma's congruence / line_congr)."""
import sys
from zp import *
from join4 import factor
for a in sys.argv[1:]:
    p, r, n1 = map(int, a.split(','))
    T = tgroup(p, r, factor(n1)); res = channels(p, r, p * p * n1, T, p, cap=3 * 10**6)
    found, leaves, capped = res
    print((p, r, n1), 'wide box', '|T|', len(T), 'leaves', leaves, 'CAPPED' if capped else '', 'channels', len(found), flush=True)
