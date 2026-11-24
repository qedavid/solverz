"""Independent arithmetic for the spike rule S5 and the theorem K3 on every row of instances.csv.
Written from scratch (no ideator code). Usage: python rows.py [csv]  -> prints per-row verdicts."""
import csv, re, math, sys
from math import gcd

def factor(m):
    f, p = {}, 2
    while p * p <= m:
        while m % p == 0: f[p] = f.get(p, 0) + 1; m //= p
        p += 1
    if m > 1: f[m] = f.get(m, 0) + 1
    return f

def mult_order(a, m):
    a %= m; x, k = a, 1
    while x != 1: x = x * a % m; k += 1
    return k

def powers(a, m):
    s, x = {1}, a % m
    while x != 1: s.add(x); x = x * a % m
    return s

def sc(q, m):
    """-1 in <q> mod m (m > 2, gcd(q, m) = 1)."""
    if m <= 2: return True
    return (m - 1) in powers(q, m)

def phi(m):
    r = m
    for p in factor(m): r = r // p * (p - 1)
    return r

def lcm(a, b): return a // gcd(a, b) * b

def parse(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(',')]

def analyse(v, k, lam, fac):
    n = k - lam
    U = 1; Vf = []
    for c in fac:
        t = 1
        while c % 2 == 0: c //= 2; t *= 2
        U *= t
        if c > 1: Vf.append(c)
    w = v // U
    out = {'n': n, 'U': U, 'w': w}
    if U == 1 or w == 1 or n <= 0 or n % 2 or gcd(n, w) != 1: return None
    R = math.isqrt(n)
    if R * R != n: return None
    s2 = n + lam * v
    if s2 < 0: return None
    s = math.isqrt(s2)
    if s * s != s2: return None
    expV = 1
    for c in Vf: expV = lcm(expV, c)
    pn = list(factor(n))
    # M_V: t mod expV with t in <q> for every prime q | n
    M = None
    for q in pn:
        P_ = powers(q, expV)
        M = P_ if M is None else M & P_
    out.update(R=R, s=s, M=M)
    parts = []
    for p in factor(w):
        sizeP = 1; expP = 1
        for c in Vf:
            t = 1
            while c % p == 0: c //= p; t *= p
            sizeP *= t; expP = max(expP, t)
        Q = w // sizeP
        expQ = 1
        for c in Vf:
            while c % p == 0: c //= p
            expQ = lcm(expQ, c)
        allsc = all(sc(q, expP) for q in pn)
        eps = [e for e in (1, -1) if (s - e * R) % sizeP == 0]
        assert len(eps) == 1, (v, k, lam, p)
        eps = eps[0]
        c = (s - eps * R) // sizeP
        assert c % 2 == 0
        spike = eps * R + c // 2
        tmul = any(t % p != 1 for t in M)
        aper = (sizeP == p) and (sc(2, expQ) or 4 * p > min(n, v - k))
        bound = Q * U // 2
        fires = allsc and tmul and aper and abs(spike) > bound
        parts.append(dict(p=p, sizeP=sizeP, Q=Q, allsc=allsc, eps=eps, c=c, spike=spike, tmul=tmul, aper=aper,
                          bound=bound, fires=fires))
    out['parts'] = parts
    out['S5'] = any(d['fires'] for d in parts)
    # K3
    ps = list(factor(w))
    k3 = None
    e2 = 0; m = n
    while m % 4 == 0: m //= 4; e2 += 1
    if m == 1 and len(ps) == 2:
        p, q = ps
        eA = max([c2 for c in Vf for c2 in [p ** i for i in range(0, 20) if c % p ** i == 0]])
        eB = max([c2 for c in Vf for c2 in [q ** i for i in range(0, 20) if c % q ** i == 0]])
        ok = sc(2, eA) and sc(2, eB)
        if ok:
            for i in range(1, 20):
                if eA % p ** i: break
                for j in range(1, 20):
                    if eB % q ** j: break
                    d = p ** i * q ** j
                    if not (sc(2, d) or phi(d) // mult_order(2, d) == 2): ok = False
        if ok:
            cong = (s - 2 ** e2) % (2 * w) == 0 or (s + 2 ** e2) % (2 * w) == 0
            k3 = 'S=empty' if U == 2 else ('even' if not cong else 'cong-ok')
    out['K3'] = k3
    return out

if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else 'instances.csv'
    for r in csv.DictReader(open(path, encoding='utf-8')):
        v, k, lam, fac = parse(r['key'])
        a = analyse(v, k, lam, fac)
        if a is None: continue
        if not (a['S5'] or a['K3']): continue
        pp = ' ; '.join(f"P={d['p']}^{round(math.log(d['sizeP'], d['p']))} sc={int(d['allsc'])} spike={d['spike']} "
                        f"bd={d['bound']} t={int(d['tmul'])} aper={int(d['aper'])}{' FIRE' if d['fires'] else ''}"
                        for d in a['parts'])
        print(r['id'], r['status'], r['key'], f"n={a['n']} s={a['s']} |U|={a['U']} |M|={len(a['M'])}",
              'S5' if a['S5'] else '-', 'K3:' + str(a['K3']), '|', pp)
