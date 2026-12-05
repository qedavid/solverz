"""H96 broken-input controls: O107 with one sign flipped / one point moved must fail the exact check;
q2check on Z140 with a planted target must recover it; a perturbed target must give 0."""
import numpy as np, sys, subprocess
P = r"problems/signed-difference-sets/objects/O107.txt"
A = np.zeros((5, 95), dtype=np.int64)
for l in open(P).read().split('\n')[1:]:
    p = l.split()
    if p: A[int(p[0]), int(p[1])] = 1 if p[2] == '+' else -1
def is_sds(A):
    for a in range(5):
        for b in range(95):
            c = int((np.roll(np.roll(A, -a, 0), -b, 1) * A).sum())
            if c != (241 if (a, b) == (0, 0) else 120): return False
    return True
B = A.copy(); B[0, 1] *= -1
C = A.copy(); z = tuple(np.argwhere(A == 0)[0]); C[z] = 1; C[0, 1] = 0
print('O107', is_sds(A), 'sign flipped', is_sds(B), 'point moved', is_sds(C))
sys.path.insert(0, '.')
import q2check, random
S = q2check.setup((140,), 121); rnd = random.Random(7)
a0 = [rnd.choice((2, -2, 1, -1, 0, 0)) for _ in S['pairs']]
w0 = q2check.wvec(S, a0); T = q2check.autoc(S, w0[None, :])[0]
info, sols = q2check.solve((140,), 121, target=T); print('planted', info.get('candidates'), len(sols), a0 in sols)
T2 = T.copy(); g = 1 if T2[1] == T2[1] else 1; T2[1] += 2; T2[S['idx'][S['add'](S['Gp'][1], S['p0'])]] -= 2
info, sols = q2check.solve((140,), 121, target=T2); print('perturbed target', info.get('candidates'), len(sols))
