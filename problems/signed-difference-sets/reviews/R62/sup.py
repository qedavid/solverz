"""Second exact method: per-fibre support enumeration (towerdfs supports) + exact cover of the class set by one support
for t0 and nV-1 supports for tau.  python sup.py OUT.jsonl CAP ID:QUOTIENT ...  (QUOTIENT like 16x2, or 'full')"""
import sys, os, json, math, subprocess
import drv
EXE3 = os.path.join(drv.HERE, 'towerdfs', 'target3', 'release', 'towerdfs.exe')

def cover(nc, A, B, nplain):
    full = (1 << nc) - 1
    Bset = set(B)
    def rec(rem, left):
        if left == 0: return rem == 0
        if rem == 0: return 0 in Bset and rec(0, left - 1)
        low = rem & -rem
        for S in B:
            if S & low and S & ~rem == 0 and rec(rem & ~S, left - 1): return True
        return False
    for S0 in A:
        if rec(full & ~S0, nplain): return S0
    return None

def run(pr, v, k, lam, q, cap):
    W = pr['oU'] // math.prod(q)
    out = {}
    for tau, d in pr['taus']:
        args = [EXE3, 'supports', ','.join(map(str, q)), str(pr['oV']), str(pr['oV']), str(pr['oV']), str(pr['m']),
                str(tau + d * pr['m']), str(tau), str(v), str(k), str(lam), cap, f'mult={W}']
        r = subprocess.run(args, capture_output=True, text=True).stdout.split('\n')
        nc = len(r[0].split()[1].split(','))
        rows = {}
        for l in r[1:]:
            if not l.strip(): continue
            a = dict(x.split('=', 1) for x in l.split()[1:])
            rows[l.split()[0]] = (a['cut'] == 'true', [int(x, 16) for x in a['supports'].split(',') if x], a['funcs'], a['nodes'])
        cutA, A, fa, na = rows['T0']; cutB, B, fb, nb = rows['TAU']
        res = cover(nc, A, B, pr['oV'] - 1)
        verdict = 'COVER' if res is not None else ('CUT' if cutA or cutB else 'NONE')
        out[f'{tau},{d}'] = dict(verdict=verdict, classes=nc, supports=(len(A), len(B)), funcs=(fa, fb), nodes=(na, nb))
    return out

if __name__ == '__main__':
    outf, cap = sys.argv[1], sys.argv[2]; T = drv.table()
    for spec in sys.argv[3:]:
        id_, qs = spec.split(':')
        st, v, k, lam, fac = T[id_]; pr = drv.params(v, k, lam, fac)
        q = sorted(pr['aU'], reverse=True) if qs == 'full' else [int(x) for x in qs.split('x')]
        q = [x for x in q if x > 1]
        res = dict(id=id_, table=st, quotient=q, W=pr['oU'] // math.prod(q), res=run(pr, v, k, lam, q, cap))
        open(outf, 'a').write(json.dumps(res) + '\n'); print(json.dumps(res), flush=True)
