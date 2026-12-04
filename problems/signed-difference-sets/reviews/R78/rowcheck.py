"""Independent recomputation of the A3 (confinement count) kills. Own code; no import from the ideator's scripts."""
import csv, re, math, sys
ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"

def fac(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def order(x, m):
    if m == 1: return 1
    o, y = 1, x % m
    while y != 1: y = y * x % m; o += 1
    return o

def gen_sub(gs, m):
    S = {1 % m}; fr = [1 % m]
    while fr:
        x = fr.pop()
        for g in gs:
            y = x * g % m
            if y not in S: S.add(y); fr.append(y)
    return S

def analyse(v, k, lam, factors, p):
    n = k - lam
    pparts = [f for f in factors if f % p == 0]
    if len(pparts) != 1: return None            # Sylow p not cyclic
    pa = 1
    while pparts[0] % (pa * p) == 0: pa *= p
    a = round(math.log(pa, p))
    Vf = [f // math.gcd(f, pa) if f % p == 0 else f for f in factors]
    Vf = [f for f in Vf if f > 1]
    Vord = v // pa; w = 1
    for f in Vf: w = w * f // math.gcd(w, f)
    n1 = n
    while n1 % p == 0: n1 //= p
    if math.gcd(n1, v) != 1: return None
    # I: t mod p^a with (t,1) in <q> mod p^a w; via <q^ord_w(q)> mod p^a
    I = set(range(1, pa)) - {t for t in range(pa) if t % p == 0}
    for q in fac(n1):
        o = order(q, w)
        I &= gen_sub([pow(q, o, pa)], pa)
    F = pa
    for f in range(1, a + 1):
        if p == 2 and f == 1:
            ok = (pa - 1) % pa in I and (5 % pa in I) if pa >= 8 else ((pa - 1) % pa in I)
            if pa == 2: ok = False
        else:
            ok = (1 + p ** f) % pa in I if p ** f < pa else False
        if ok: F = p ** f; break
    vpn = 0; nn = n
    while nn % p == 0: nn //= p; vpn += 1
    return dict(p=p, a=a, pa=pa, V=Vord, Vf=Vf, w=w, n=n, n1=n1, I=sorted(I), F=F, vpn=vpn)

def a3(r, k):
    p, F, V, n, pa = r['p'], r['F'], r['V'], r['n'], r['pa']
    Feff = F
    note = ''
    if p == 2 and F == 2 and r['vpn'] % 2 == 1:
        Feff = 4; note = 'p=2,F=2,v2(n) odd -> F_eff=4'
    if Feff >= pa: return False, 'not confined ' + note
    dmax = p * p - 1 if p > 2 else 4
    bound = dmax * Feff * V / (p * (p - 1)) if p > 2 else 2 * Feff * V
    if n > bound: return True, 'n=%d > %s %s' % (n, bound, note)
    for k1 in range(0, min(k, Feff * V) + 1):
        if (k - k1) % p or k - k1 > (pa - Feff) * V: continue
        if p * k1 < (p - 1) * n: continue
        return False, 'k1=%d feasible, bound %s %s' % (k1, bound, note)
    return True, 'k1 infeasible (bound %s) %s' % (bound, note)

if __name__ == '__main__':
    ids = sys.argv[1:]
    rows = {x['id']: x for x in csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8'))}
    for i in ids:
        x = rows[i]
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key'])
        v, k, lam = int(m[1]), int(m[2]), int(m[3]); factors = [int(t) for t in m[4].split(',')]
        n = k - lam
        out = []
        for p in fac(math.gcd(v, n)):
            r = analyse(v, k, lam, factors, p)
            if r is None: out.append('p=%d: n/a' % p); continue
            kill, why = a3(r, k)
            out.append('p=%d a=%d V=%s w=%d n=%d |I|=%d F=%d kill=%s (%s)' % (p, r['a'], r['Vf'], r['w'], n, len(r['I']), r['F'], kill, why))
        print(i, x['key'], x['status'], ' | '.join(out))
