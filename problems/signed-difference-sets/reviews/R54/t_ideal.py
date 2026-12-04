# t_ideal.py M:q ...: xeng's valuation conditions against ideals computed by definition (Hermite forms of products).
#  (1) P_i = (q, pi, f_i(zeta)) has index q^f; (2) prod P_i^E = (q); (3) {x : v_{P_i}(x) >= a} (xeng.cols) = P_i^a as
#  lattices, a = 1..2E+1 (capped); (4) sigma_t(P_i) = P_perm_t(i) for t = -1 and two more units.
import sys, time
import xeng as X
def det(T):
    p = 1
    for i in range(len(T)): p *= T[i][i]
    return p
for arg in sys.argv[1:]:
    M, q = map(int, arg.split(':')); t0 = time.time()
    R = X.Ring.get(M); d = R.d
    P = X.primes_above(M, q)
    one = [[1 if j == i else 0 for j in range(d)] for i in range(d)]
    Ps = [X.ideal_mul(R, one, X.prime_gens(M, q, i), q) for i in range(P.g)]
    ok1 = all(det(T) == q ** P.f for T in Ps)
    prod = one
    for T, i in zip(Ps, range(P.g)):
        for _ in range(P.E): prod = X.ideal_mul(R, prod, X.prime_gens(M, q, i), q ** (P.g * P.E))
    ok2 = prod == [[q if j == i else 0 for j in range(d)] for i in range(d)]
    ok3 = True; amax = min(2 * P.E + 1, 7)
    for i in range(min(P.g, 3)):
        cur = one
        for a in range(1, amax + 1):
            cur = X.ideal_mul(R, cur, X.prime_gens(M, q, i), q ** a)
            m = -(-a // P.E); N = q ** m
            T = X.congruence_lattice(d, P.cols(i, a, N), N)
            if X.ideal_hnf(T, d) != cur: ok3 = False; print('  MISMATCH', M, q, 'prime', i, 'exponent', a)
            if det(cur) != q ** (P.f * a): ok3 = False; print('  INDEX', M, q, i, a)
    ok4 = True
    us = X.units(M)
    for t in [M - 1, us[len(us) // 3], us[len(us) // 2]]:
        pm = P.perm(t % P.M1 if P.M1 > 1 else 1)
        for i in range(P.g):
            img = X.ideal_hnf([R.sigma(row, t) for row in Ps[i]], d)
            if img != Ps[pm[i]]: ok4 = False; print('  PERM', M, q, t, i)
    print('M=%d q=%d: phi %d, E %d, f %d, g %d: index %s, product %s, valuations(a<=%d) %s, Galois action %s  (%.1f s)' % (M, q, d, P.E, P.f, P.g, ok1, ok2, amax, ok3, ok4, time.time() - t0), flush=True)
