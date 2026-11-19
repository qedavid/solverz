"""Probe F3's own engines (imported read-only) on the 16 rows, on rows outside the hypothesis, and on edge inputs."""
import sys
sys.path.insert(0, r'problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/F3-classify')
sys.dont_write_bytecode = True
import fibre, z2
cases = [(375, 26, 1, [5, 5, 15]), (405, 88, 7, [3, 3, 45]), (405, 88, 7, [9, 45]), (405, 97, 16, [9, 45]), (405, 88, 7, [3, 3, 3, 15]),
         (384, 372, 308, [2, 8, 24]), (384, 372, 308, [2, 2, 4, 24]),
         (216, 165, 84, [3, 3, 24]), (216, 165, 84, [3, 72]), (270, 189, 108, [3, 90]), (216, 165, 84, [6, 6, 6]),
         (375, 26, 1, [5, 75]), (375, 26, 1, [375])]
for v, k, lam, fac in cases:
    print((v, k, lam, fac), 'decide:', fibre.decide(v, k, lam, fac)[0], '| Z2:', z2.rule_Z2(v, k, lam, fac)[0], flush=True)
