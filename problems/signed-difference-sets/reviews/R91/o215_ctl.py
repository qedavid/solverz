"""Kill test 1 of Angle 4 on the stored set O215 ((160, 40, 4) in Z2 x Z80): G1-G3 read off the actual set."""
import numpy as np
from a4_engine import vec_list, acorr
L = open('../../../objects/O215.txt').read().split('\n')[1:]
D = np.zeros((2, 80), dtype=np.int64)
for l in L:
    if l.strip(): a, b, sg = l.split(); D[int(a), int(b)] = 1 if sg == '+' else -1
# SDS check
ac = [int(sum(D[a, b] * D[(a + g1) % 2, (b + g2) % 80] for a in range(2) for b in range(80))) for g1 in range(2) for g2 in range(80)]
assert ac[0] == 40 and all(x == 4 for x in ac[1:]), 'not an SDS'
W = D[:, :40] + D[:, 40:]                       # contraction mod the involution 40 of Z80
F1, Fk = W[0] + W[1], W[0] - W[1]
assert np.all(F1 % 2 == 0) and np.all(Fk % 2 == 0), 'G1 integrality fails'
Z1, Zk = F1 // 2, Fk // 2
print('Z1 sum', Z1.sum(), 'acorr', acorr(Z1)[:3], 'Zk sum', Zk.sum(), 'acorr', acorr(Zk)[:3], 'max|Z1|+|Zk|', (abs(Z1) + abs(Zk)).max())
def centres(z): return [c for c in range(40) if all(z[(3 * x + c) % 40] == z[(x + c) % 40] for x in range(40))]
c1, ck = centres(Z1), centres(Zk); print('centres Z1', c1, 'Zk', ck)
L1 = vec_list(40, 3, 2, 9, 4, [13]); Lk = vec_list(40, 3, 2, 9, 0, [3, -3])
z1 = np.roll(Z1, -c1[0]); zk = np.roll(Zk, -c1[0])
print('Z1 (centred) in L1:', any(np.array_equal(z1, x) for x in L1), '; Zk a translate of an Lk element:',
      any(np.array_equal(zk, np.roll(x, c)) for x in Lk for c in range(40)))
