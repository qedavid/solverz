# t_stab.py maxphi: the group fixing every prime above n. Mine (xeng.stabiliser: every unit t tested on every prime,
# through f_i(zeta^t)) against the formula the target uses (t mod M_q in <q> mod M_q for every q | n), and the
# conjugation pairing: mine (perm of t = -1) against "self-conjugate iff -1 in <q> mod M_q". All universe pairs.
import sys, json
import xeng as X
maxphi = int(sys.argv[1])
U = [o for o in json.load(open('universe.json')) if o['d'] <= maxphi]
bad = 0; n_ok = 0; mgt24 = 0
for o in U:
    M, n = o['M'], o['n']
    H = set(X.stabiliser(M, n))
    Tp = set(X.units(M))
    for q in X.prime_factors(n):
        Mq = M
        while Mq % q == 0: Mq //= q
        gen = {pow(q, e, Mq) for e in range(X.mult_order(q, Mq))} if Mq > 1 else {0}
        Tp = {t for t in Tp if Mq == 1 or t % Mq in gen}
        P = X.primes_above(M, q)
        cj = P.perm(M - 1 if M > 1 else 1)
        selfc_mine = all(cj[i] == i for i in range(P.g))
        selfc_formula = Mq <= 2 or (Mq - 1) in gen
        if selfc_mine != selfc_formula or (not selfc_mine and any(cj[i] == i for i in range(P.g))):
            bad += 1; print('CONJ', M, n, q)
        if P.g != X.euler_phi(Mq) // X.mult_order(q, Mq): bad += 1; print('G', M, n, q)
    if H != Tp: bad += 1; print('STAB', M, n, len(H), len(Tp))
    n_ok += 1; mgt24 += M > 24
print(n_ok, 'pairs (', mgt24, 'with M > 24 ), disagreements:', bad)
