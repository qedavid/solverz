"""Control for the quotient search: on every row with a known rigid set (U a p-group), every proper quotient type of U
(order <= MAXO) must come out QFEAS (or CUT), never NONE.  python qctl.py OUT.jsonl CAP MAXO"""
import sys, os, json, math, subprocess
import drv, qdrv
outf, cap, maxo = sys.argv[1], sys.argv[2], int(sys.argv[3])
done = set()
if os.path.exists(outf): done = {(json.loads(l)['id'], tuple(json.loads(l)['quotient'])) for l in open(outf)}
S = drv.known_sets(); seen = set()
for id_, (v, k, lam_, fac, s) in sorted(S.items(), key=lambda kv: kv[1][0]):
    pr = drv.params(v, k, lam_, fac)
    if pr is None or (v, k, lam_, tuple(fac)) in seen or len(drv.primes(pr['oU'])) != 1: continue
    seen.add((v, k, lam_, tuple(fac)))
    tot = sum(1 if c == '+' else -1 if c == '-' else 0 for c in s)
    p, lam = qdrv.ptype(pr['aU'])
    for tau, d in pr['taus']:
        if abs(tot) != tau * pr['oV'] + d * pr['m']: continue
        for q in qdrv.quotients(p, lam, min(maxo, pr['oU'] // p)):
            if (id_, tuple(q)) in done: continue
            W = pr['oU'] // math.prod(q)
            args = [drv.EXE, 'search', ','.join(map(str, q)), str(pr['oV']), str(pr['oV']), str(pr['oV']), str(pr['m']),
                    str(tau + d * pr['m']), str(tau), str(v), str(k), str(lam_), cap, f'mult={W}']
            r = subprocess.run(args, capture_output=True, text=True)
            res = dict(id=id_, key=f'SDS({v},{k},{lam_},{fac})', tau=tau, quotient=q, W=W, out=r.stdout.strip() or r.stderr.strip()[-200:])
            open(outf, 'a').write(json.dumps(res) + '\n'); print(json.dumps(res), flush=True)
