"""(3; Z_34; 25): channels semi-invariant under the affine map x -> u0 x + g, g = 17 (not removable by translation since
gcd(|T|, |Fix u0|) = 2).  The ideator's triples.py declared this triple DEAD-exact with centre 0 only."""
import zp
from zp import *
from join4 import factor
p, r, n1 = 3, 34, 25
T = tgroup(p, r, factor(n1)); u0 = next(u for u in T if len(powers(u, r)) == len(T))
for g in (0, 17):
    zp.orbits = lambda u, rr, g=g: _orbs(u, rr, g)
    def _orbs(u, rr, g):
        seen = set(); out = []
        for x in range(rr):
            if x in seen: continue
            o = [x]; y = (u * x + g) % rr
            while y != x: o.append(y); y = (u * y + g) % rr
            seen |= set(o); out.append(o)
        return out
    found, leaves, capped = channels(p, r, n1, T, 1)
    print('g', g, '|T|', len(T), 'u0', u0, 'leaves', leaves, 'capped' if capped else '', 'channels', len(found))
    if found:
        (s, j), Y = found[0]; print('  example (eta = %+d zeta^%d):' % (s, j), sorted(Y.items())[:6], 'check Y Y* = n\':', is_scalar(Y, r, p, n1))
