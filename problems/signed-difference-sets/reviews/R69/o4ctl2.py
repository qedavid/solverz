"""H98: quick broken-input controls on O4's orbsearch.exe: (25,24,-1) Z5^2 units orbits with true mu = 24 (set expected)
and with mu = 20, 28 (none expected)."""
import o4ctl as C
import pdscore as P
shape = [5, 5]
orbs = [sorted(C.idx(x, shape) for x in c) for c in P.rational_classes(shape)]
for mu in (24, 20, 28):
    C.run('N53_mu%d' % mu, shape, 12, 1, mu, orbs, mode='first', cap=120)
