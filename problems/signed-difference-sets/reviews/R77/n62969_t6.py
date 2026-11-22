"""Ideator's own T6 machinery on N62969 with the rprime cap raised (run from scratch/ideator/g3)."""
import sys, functools
sys.argv = ['x']; sys.path.insert(0, '.')
import zvec
zvec.rprime = functools.partial(zvec.rprime, cap=400_000_000)
import scan
scan.zvectors = zvec.zvectors
import importlib.util, types
src = open('ram.py').read().replace('\nmain()', '\n')
ram = types.ModuleType('ram'); exec(compile(src, 'ram.py', 'exec'), ram.__dict__)
row = ('N62969', 473, 265, 12, [473], '')
p, V, vfac, nV, s = scan.row_data(473, 265, 12, [473])
M1, eV = ram.mram(p, vfac, nV); sizes = ram.orbits_V(vfac, M1); R = ram.reachable(sizes)
print('M1', M1, 'sizes', sizes)
print('T1', scan.feasible(row, use_T2=False, use_T3=False, use_T5=False)[:2])
orig = scan.slice_opts
scan.slice_opts = lambda z, p_, V_, nV_, cyc, a, b: [o for o in orig(z, p_, V_, nV_, cyc, a, b) if ((o[0] + z) // 2, (o[0] - z) // 2) in R]
print('T1+T6', scan.feasible(row, use_T2=False, use_T3=False, use_T5=False)[:2])
