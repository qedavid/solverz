"""Second-engine jobs: rows -> orbits -> orbsearch. Usage: python jobs.py <out.tsv> <cap> <threads> <spec>...
spec: ROW:mode   mode = c9 (gcd 1, M = cap <p> over p | n), m2 (M' from n1 | n, gcd(n1,v)=1, n1 > mu; linear orbits
when gcd(v,n) = 1), m2aff (affine classes), units (all units, forced zero at 0: P3 rows)."""
import sys, math, itertools, json, time
from concurrent.futures import ThreadPoolExecutor
import rows, drive, s8_check as s8
import lowprio
inst = rows.instances()

def m2_group(v, n, mu, e):
    ps = [p for p in s8.factor(n) if v % p]
    best = None
    for mask in range(1, 2 ** len(ps)):
        sub = [p for i, p in enumerate(ps) if mask >> i & 1]
        n1 = math.prod(p ** s8.factor(n)[p] for p in sub)
        if n1 <= mu: continue
        M = None
        for p in sub: M = drive.powers(p, e) if M is None else M & drive.powers(p, e)
        if best is None or len(M) > len(best[1]): best = (n1, M)
    return best

def generator(M, e):
    for t in sorted(M):
        if len(drive.powers(t, e)) == len(M): return t
    return None

def jobs_for(rid, mode):
    I = inst[rid]; shape = list(I['shape']); v, k, lam = I['v'], I['k'], I['lam']
    n, s, m, z, mu = drive.row_params(v, k, lam); e = math.lcm(*shape)
    if mode == 'c9':
        assert math.gcd(v, n) == 1
        M = drive.mult_group(shape, list(s8.factor(n)))
        return [(rid, 'c9 |M|=%d' % len(M), shape, k, lam, drive.orbits_affine(shape, M), -1)]
    if mode == 'm2':
        assert math.gcd(v, n) == 1
        n1, M = m2_group(v, n, mu, e)
        return [(rid, 'm2 n1=%d |M|=%d' % (n1, len(M)), shape, k, lam, drive.orbits_affine(shape, sorted(M)), -1)]
    if mode == 'm2aff':
        n1, M = m2_group(v, n, mu, e)
        t = generator(M, e); f = len(M)
        E = drive.elements(shape)
        img = {tuple(((t - 1) * c) % a for c, a in zip(x, shape)) for x in E}
        # coset representatives of G / (t-1)G
        seen = set(); reps = []
        for x in E:
            if x in seen: continue
            reps.append(x)
            for y in img: seen.add(tuple((c + d) % a for c, d, a in zip(x, y, shape)))
        c = sum(t ** j for j in range(f))
        out = []
        for g0 in reps:
            per = any((c * gc) % a for gc, a in zip(g0, shape))
            out.append((rid, 'm2aff n1=%d t=%d f=%d g0=%s%s' % (n1, t, f, g0, ' periodic' if per else ''), shape, k, lam,
                        drive.orbits_affine(shape, [t], g0), -1))
        return out
    if mode == 'units':
        U = [t for t in range(1, e) if math.gcd(t, e) == 1] or [1]
        return [(rid, 'units |U|=%d zero at 0' % len(U), shape, k, lam, drive.orbits_affine(shape, U), 0)]
    if mode == 'neg':
        return [(rid, 'neg (x,-x), zero at 0', shape, k, lam, drive.orbits_affine(shape, [1, -1]), 0)]
    if mode == 'free':
        return [(rid, 'free', shape, k, lam, [[i] for i in range(v)], -1)]
    raise ValueError(mode)

if __name__ == '__main__':
    out, cap, th = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    js = []
    for spec in sys.argv[4:]:
        rid, mode = spec.split(':')[:2]
        only = spec.split(':')[2] if spec.count(':') == 2 else None
        js += [j for j in jobs_for(rid, mode) if only is None or ('g0=(%s)' % only.replace('_', ', ')) in j[1]]
    def work(j):
        rid, desc, shape, k, lam, orbs, fz = j
        res, st = drive.run(shape, k, lam, orbs, cap=cap, forced_zero=fz, tag=rid)
        ok = drive.check_set(shape, k, lam, st) if st else None
        line = '\t'.join([rid, inst[rid]['key'], desc, str(len(orbs)), res, '' if st is None else ('SETOK ' if ok else 'SETBAD ') + st])
        with open(out, 'a') as f: f.write(line + '\n')
        print(line[:220], flush=True)
    with ThreadPoolExecutor(th) as ex: list(ex.map(work, js))
