"""H96 controls for n475.py: n=4 must contain G'-2d0 (all 34 orbits) and P-2d0; planted targets must be recovered."""
import sys, io, contextlib
sys.path.insert(0, '.')
import n475
buf = io.StringIO()
with contextlib.redirect_stdout(buf): sols, orbits, sup, clsA = n475.main(4)
inK = [oi for oi, O in enumerate(orbits) if all(x % 5 == 0 for x in O) and oi != 0]
Pset = [oi for oi in inK if orbits[oi][0] % 19 == 0]
print('n=4: solutions', len(sols), 'G-2d0 found', sorted(inK) in sols, 'P-2d0 found', sorted(Pset) in sols, 'P orbits', Pset)
for seed in (1, 2, 3):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf): n475.main(121, seed)
    print('plant', seed, [l for l in buf.getvalue().split('\n') if l.startswith(('planted', 'exact', 'mod-p', 'grid'))])
