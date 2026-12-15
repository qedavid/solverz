"""Small completeness controls for a1.enum_x0: known flat integer vectors must be found."""
from common import Grp
from a1 import enum_x0
for w, n in ((7, 4), (13, 9), (7, 16), (13, 36), (21, 16)):
    print(w, n, enum_x0(Grp([w]), n, 0, 3, [(0, 0, 0, 0)], 10_000_000))
