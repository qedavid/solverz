import sys, itertools, math
sys.argv = ['x', '200', 'nc']
from s1mine import *
# controls: print a few cases, then perturb F and use a bad t
sets = lib.load_objects() + lib.load_johnson()
shown = 0; pert_ok = 0; pert = 0; badt_fail = 0; badt = 0
for name, inv, v, k, lam, D in sets:
    n = k - lam
    for dq in itertools.product(*[divisors(d) for d in inv]):
        vq = math.prod(dq)
        if vq > 200 or vq == 1: continue
        for p in primes_of(vq):
            if p == 2: continue
            pp, hp = pfactor_inv(dq, p)
            if len(pp) != 1: continue
            h = vq // pp[0]
            if gcd(n, h) != 1 or not (hp and lcm_list(hp) != h): continue
            s = round(math.log(pp[0], p)); w = lcm_list(hp)
            ts = find_t(pp[0], w, n, p, s)
            if not ts: continue
            F = {}
            for x, a in D.items():
                y = tuple(u % e for u, e in zip(x, dq)); F[y] = F.get(y, 0) + a
            F = {x: a for x, a in F.items() if a}
            if shown < 4: print(name, dq, p, s, n, ts[:3], len(F), autocorr_ok(list(dq), F, n)); shown += 1
            # perturbation
            i0 = [j for j, d in enumerate(dq) if d % p == 0][0]; z = tuple((dq[j] // pp[0] if j == i0 else 0) for j in range(len(dq))); G2 = dict(F); G2[z] = G2.get(z, 0) + 1
            s1, fx = test(list(dq), G2, n, p, ts[0], s); pert += 1; pert_ok += bool(s1)
            # a t that is 1 mod w, unit, but outside H2 / not of the required shape
            E = pp[0] * w
            bad = [x for x in range(2, E) if gcd(x, E) == 1 and x % w == 1 % w and x not in find_t(pp[0], w, n, p, s)]
            if bad:
                s1, fx = test(list(dq), F, n, p, bad[0], s); badt += 1; badt_fail += (not fx)
print('perturbed: S1 still holds in', pert_ok, 'of', pert)
print('bad t: no fixed translate in', badt_fail, 'of', badt)
