"""N62969 (473, 265, 12): compare the refuter's zlb Z list with the ideator's rprime at a higher cap."""
import sys, math
sys.path.insert(0, "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/ideator/g3")
import zvec
import zlb
p, V, n, lam, v = 11, 43, 253, 12, 473
s = math.isqrt(n + lam * v)
A = zlb.z_lb(p, V, n, lam, s)
Rs = zvec.rprime(p, 23, cap=400_000_000)
B = set()
for R in Rs:
    for sh in range(p): B.add(tuple(s // p + R[(j + sh) % p] for j in range(p)))
B = {Z for Z in B if max(abs(z) for z in Z) <= V}
print('s', s, 'zlb', len(A), 'ideator rprime', len(B), 'equal', A == B)
