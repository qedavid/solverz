"""Driver: python killtest.py p a V1 [V2 ...]  -- all n coprime to |V| up to the Parseval maximum."""
import sys, math
from mitm import run, confined
from rowcheck import analyse
p, a = int(sys.argv[1]), int(sys.argv[2]); Vf = [int(t) for t in sys.argv[3:]]
pa = p ** a; Vo = math.prod(Vf); v = pa * Vo
nmax = int(v * v / (v - v // p))
ns = []; Fs = {}
for n in range(1, nmax + 1):
    if math.gcd(n, Vo) != 1: continue
    r = analyse(v, n, 0, [pa] + Vf, p) if n % p == 0 else None
    if n % p:      # p does not divide n: I from the primes of n
        r = analyse(v * 1, n * 1, 0, [pa] + Vf, p) if False else None
    # compute F for every n (p need not divide n here; A1 needs no p | n)
    from rowcheck import fac, order, gen_sub
    w = 1
    for f in Vf: w = w * f // math.gcd(w, f)
    n1 = n
    while n1 % p == 0: n1 //= p
    I = {t for t in range(1, pa) if t % p}
    for q in fac(n1): I &= gen_sub([pow(q, order(q, w), pa)], pa)
    F = pa
    for f in range(1, a + 1):
        if p == 2 and f == 1: ok = pa >= 4 and (pa - 1) in I and (pa < 8 or 5 in I)
        else: ok = p ** f < pa and (1 + p ** f) % pa in I
        if ok: F = p ** f; break
    vpn = 0; nn = n
    while nn % p == 0: nn //= p; vpn += 1
    Fs[n] = (F, vpn, len(I)); ns.append(n)
out = run(p, a, Vf, ns)
for n in ns:
    sols, X, imgs, els = out[n]
    F, vpn, nI = Fs[n]
    if not sols: continue
    nconf = 0; nconf2 = 0
    for s in sols:
        f = {}
        for vi, el in enumerate(els):
            pre = imgs[X[s[vi]]]
            for u in range(pa): f[(u, el)] = pre[u]
        c = confined(f, pa, p, F, els, Vf) if F < pa else None
        nconf += bool(c)
        if F < pa and not c and 2 * F <= pa: nconf2 += confined(f, pa, p, 2 * F, els, Vf)
    print('RESULT G=Z_%d x %s n=%d |I|=%d F=%d v_p(n)=%d: %d X, confined %s, fails %s (of which confined at 2F: %d)'
          % (pa, Vf, n, nI, F, vpn, len(sols), nconf if F < pa else 'n/a', (len(sols) - nconf) if F < pa else 'n/a', nconf2), flush=True)
