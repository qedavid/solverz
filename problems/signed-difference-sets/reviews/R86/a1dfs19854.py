"""Completeness control for a1.enum_x0: on N19854 (exists, O447) the DFS must find X0 solutions."""
from common import Grp
from a1 import enum_x0
H = Grp([91])
print(enum_x0(H, 81, 3, 3, [(0, 0, 0, 0)], 400_000_000), flush=True)
