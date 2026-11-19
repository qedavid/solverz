"""Compare H90's exact Fincke-Pohst list (fpl.exe) with sct.n100_list for d = 16 (and 32 if present)."""
import sys, os, sct
from listcheck import reduce
for d in (16, 32):
    f = 'lists/%d_100.txt' % d
    if not os.path.exists(f): continue
    L = open(f).read().splitlines()
    fp = {tuple(int(t) for t in l.split()) for l in L[1:]}
    mine = {reduce(a, d) for a in sct.n100_list(d)}
    print(d, L[0], 'fpl', len(fp), 'hand', len(mine), 'equal', fp == mine)
