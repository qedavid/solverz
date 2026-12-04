"""Quotient search: a row has no SDS if, for some quotient U/W, the pushforward problem (fibres U/W -> [-|W|, |W|],
each nontrivial character class of U/W on exactly one fibre with value m*root, coset checks) has no solution.
python qdrv.py OUT.jsonl CAP MAXORDER ID...   (U a p-group; quotient types mu <= lambda componentwise)"""
import sys, os, json, math, itertools, subprocess
import drv

def ptype(aU):
    p = drv.primes(math.prod(aU)); assert len(p) == 1, 'p-groups only'
    p = p[0]
    lam = sorted([round(math.log(a, p)) for a in aU if a > 1], reverse=True)
    return p, lam

def quotients(p, lam, maxorder):
    out = []
    for mu in itertools.product(*[range(l + 1) for l in lam]):
        if list(mu) != sorted(mu, reverse=True) or sum(mu) == 0: continue
        if p ** sum(mu) > maxorder: continue
        out.append([p ** e for e in mu if e > 0])
    return sorted(out, key=lambda q: (math.prod(q), -max(q), q))

if __name__ == '__main__':
    outf, cap, maxo = sys.argv[1], sys.argv[2], int(sys.argv[3])
    T = drv.table()
    for id_ in sys.argv[4:]:
        st, v, k, lam_, fac = T[id_]; pr = drv.params(v, k, lam_, fac)
        p, lam = ptype(pr['aU'])
        for tau, d in pr['taus']:
            for q in quotients(p, lam, maxo):
                W = pr['oU'] // math.prod(q)
                q2 = dict(pr, aU=q, aV=[pr['oV']])
                args = [drv.EXE, 'search', ','.join(map(str, q)), str(pr['oV']), str(pr['oV']), str(pr['oV']), str(pr['m']),
                        str(tau + d * pr['m']), str(tau), str(v), str(k), str(lam_), cap, f'mult={W}']
                r = subprocess.run(args, capture_output=True, text=True)
                res = dict(id=id_, tau=tau, delta=d, quotient=q, W=W, out=r.stdout.strip() or r.stderr.strip()[-200:])
                open(outf, 'a').write(json.dumps(res) + '\n'); print(json.dumps(res), flush=True)
                if res['out'].startswith('NONE'): break
