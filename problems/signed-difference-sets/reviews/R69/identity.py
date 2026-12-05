"""H98: check the complement identity D D^(-1) = (v-2-4m)G + 1 + 2(N + N^(-1)) + 4 N N^(-1) (zero at 0) on random D,
and the row parameters (n, s, m, mu, PDS, eigenvalues, multiplicities) of the 8 rows by exact arithmetic."""
import random, math
from fractions import Fraction as F
import pdscore as P
random.seed(1)
for shape in ([3, 9], [2, 6], [15], [3, 3, 3]):
    E = P.elements(shape); v = len(E); zero = tuple(0 for _ in shape)
    for trial in range(20):
        D = {x: (0 if x == zero else random.choice((1, -1))) for x in E}
        N = [x for x in E if D[x] == -1]; m = len(N); Ns = set(N)
        for g in E:
            lhs = sum(D[x] * D[P.add(x, g, shape)] for x in E)
            nn = sum(1 for a in N if P.add(a, g, shape) in Ns)          # (N N^(-1))(g) = #{a in N: a + g in N}
            rhs = (v - 2 - 4 * m) + (1 if g == zero else 0) + 2 * ((g in Ns) + (P.neg(g, shape) in Ns)) + 4 * nn
            assert lhs == rhs, (shape, g)
print('identity ok on random D')
rows = [('N1333', 81, 80, 19), ('N15178', 243, 242, 1), ('N15206', 243, 242, 49), ('N15235', 243, 242, 161),
        ('N15237', 243, 242, 161), ('N12765', 225, 224, 55), ('N15360', 244, 243, 74), ('N15361', 244, 243, 74)]
for rid, v, k, lam in rows:
    n = k - lam; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    m = (k - s) // 2; mu = lam + v - 2 * s; assert 4 * m == n - 1 + mu
    pds = (v, m, mu // 4 - 1, mu // 4) if mu % 4 == 0 else None
    r = math.isqrt(n); sq = r * r == n
    if sq:
        e1, e2 = (r - 1) // 2, -(r + 1) // 2
        f = F(-m - (v - 1) * e2, e1 - e2)                               # multiplicity of e1: m + f e1 + g e2 = 0
        extra = 'eig %d,%d mult f=%s; s/sqrt n = %s' % (e1, e2, f, F(s, r))
    else:
        extra = 'n not square; conference type would need m = (v-1)/2 = %s' % F(v - 1, 2)
    print(rid, 'n=%d s=%d m=%d mu=%d mu%%4=%d PDS=%s' % (n, s, m, mu, mu % 4, pds), extra)
