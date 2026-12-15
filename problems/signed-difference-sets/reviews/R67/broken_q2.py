"""H96: q2check planted control near the real weight (Z140): planted W recovered; perturbed target gives 0."""
import sys, random
sys.path.insert(0, '.')
import q2check
for seed in (7, 8, 9):
    S = q2check.setup((140,), 121); rnd = random.Random(seed)
    a0 = [rnd.choice((2, -2)) for _ in S['pairs']]
    for j in rnd.sample(range(len(a0)), 3): a0[j] = rnd.choice((1, -1, 0))
    w0 = q2check.wvec(S, a0); T = q2check.autoc(S, w0[None, :])[0]
    info, sols = q2check.solve((140,), 121, target=T)
    T2 = T.copy(); j = S['idx'][S['add'](S['Gp'][1], S['p0'])]; T2[1] += 2; T2[j] -= 2
    info2, sols2 = q2check.solve((140,), 121, target=T2)
    print('seed', seed, 'weight', int(T[0]) // 2, 'cands', info.get('candidates'), 'sols', len(sols), 'recovered', a0 in sols, '| perturbed: cands', info2.get('candidates'), 'sols', len(sols2))
