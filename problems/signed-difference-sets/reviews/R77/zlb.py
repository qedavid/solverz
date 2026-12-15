"""Second Z enumeration (refuter's own code for the Legendre factorisation): Z = s/p + m*(L*B), m = product of
q^(e/2) over self-conjugate q | n/p, B integer with BB* = n' + mu*P, B fixed by T' = cap <q> mod p (q | n')."""
import math, json, sys
from rows import *
import indep

def z_lb(p, V, n, lam, s, cap=50_000_000):
    nV = n // p; m = 1; n1 = 1
    for q, e in fac(nV).items():
        if indep.selfconj(q, p):
            if e % 2: return set()
            m *= q ** (e // 2)
        else: n1 *= q ** e
    T = set(range(1, p))
    for q in fac(n1): T &= indep.cyc(q, p)
    seen, orbs = set(), []
    for x in range(p):
        if x in seen: continue
        o = sorted({x * t % p for t in T}); seen |= set(o); orbs.append(o)
    L = [0] + [1 if pow(x, (p - 1) // 2, p) == 1 else -1 for x in range(1, p)]
    out = set(); nodes = [0]
    for sig in range(-(p // 2), p // 2 + 1):
        if ((p - 1) * n1 + sig * sig) % p: continue
        N = ((p - 1) * n1 + sig * sig) // p
        sizes = [len(o) for o in orbs]
        suf = [0] * (len(orbs) + 1)
        for i in range(len(orbs) - 1, -1, -1): suf[i] = suf[i + 1] + sizes[i]
        def dfs(i, vals, ssum, ssq):
            nodes[0] += 1
            if nodes[0] > cap: raise RuntimeError('cap')
            if i == len(orbs):
                if ssum != sig or ssq != N: return
                B = [0] * p
                for o, b in zip(orbs, vals):
                    for x in o: B[x] = b
                ac = [sum(B[j] * B[(j + d) % p] for j in range(p)) for d in range(p)]
                if len(set(ac[1:])) != 1 or ac[0] - ac[1] != n1: return
                R = [sum(L[(x - y) % p] * B[y] for y in range(p)) for x in range(p)]
                Z = [s // p + m * r for r in R]
                for sh in range(p): out.add(tuple(Z[(j + sh) % p] for j in range(p)))
                return
            sz = sizes[i]; rest = suf[i + 1]
            b = math.isqrt((N - ssq) // sz)
            for val in range(-b, b + 1):
                q = ssq + sz * val * val; r = sig - ssum - sz * val
                if rest == 0:
                    if r or q != N: continue
                elif r * r > rest * (N - q): continue
                dfs(i + 1, vals + [val], ssum + sz * val, q)
        dfs(0, [], 0, 0)
    return {Z for Z in out if max(abs(z) for z in Z) <= V and indep.autoc_ok(Z, p, lam * V) and sum(Z) == s
            and sum(z * z for z in Z) == n + lam * V}

if __name__ == '__main__':
    # cross-check against indep_orbit.jsonl counts, then analyse the rows missing there
    done = {}
    for l in open('indep_orbit.jsonl'):
        d = json.loads(l); done[(d['id'], d['p'])] = d
    indep_z = indep.z_orbit
    out = open('indep_lb.jsonl', 'w')
    for rid, st, v, k, lam, inv in rows():
        if st != 'open': continue
        for p in shape_primes(v, k, lam, inv):
            n = k - lam; V = v // p; s = math.isqrt(n + lam * v)
            indep.z_orbit = lambda p_, V_, n_, lam_, s_: (z_lb(p_, V_, n_, lam_, s_), -1)
            r = indep.analyse(rid, v, k, lam, inv, p, 'lb')
            d = done.get((rid, p))
            if d and 'nZ' in d and 'nZ' in r and (d['nZ'] != r['nZ'] or d['W'] != r['W'] or d['T6'] != r['T6']):
                print('MISMATCH', rid, p, d, r, flush=True)
            out.write(json.dumps(r) + '\n'); out.flush()
            print(r, flush=True)
