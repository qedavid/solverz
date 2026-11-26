"""Negative control for objects_cw.check: one sign flipped breaks the congruences (test has teeth)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from objects_cw import cw_singer, product, inflate, check, is_cw
objs = {'S5xCW4_4': product(cw_singer(5), [1, 1, 1, -1]), 'S3': cw_singer(3), 'S5': cw_singer(5),
        'S3xCW4_4^5': inflate(product(cw_singer(3), [1, 1, 1, -1]), 5)}
for nm, w in objs.items():
    x = next(i for i, a in enumerate(w) if a); u = list(w); u[x] = -u[x]
    print(nm, 'is_cw', is_cw(w), '-> flipped is_cw', is_cw(u), 'check(flipped) =', check(u)[:3])
