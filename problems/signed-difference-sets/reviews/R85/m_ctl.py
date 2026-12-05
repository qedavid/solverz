# Controls for Lemma M / M1-M3 on every stored set with n = p^(2a), p | v (independent code).
# For each character psi of V (p'-part) of order w > 1: A_psi = sum_u psi(D_u)[u]; record whether p | psi(X_0) in Z[zeta_w]
# (exact: the contraction of X_0 to Z_w reduced mod (Phi_w, p)), whether A_psi is a monomial, and whether p has
# exactly two primes, not self-conjugate, in Q(zeta_w). Lemma M1 predicts: two primes => divisible or monomial.
# M3 (when its hypothesis holds for the set's parameters) predicts every fibre sum X_0(x) = 0 mod p.
import os, re, sys, math, itertools, cmath
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
HDR = re.compile(r"^(C\d+(?:xC\d+)*)\s*\((\d+),(\d+),(-?\d+)\)")
def load(path):
    L = [l.strip() for l in open(path, encoding='utf-8') if l.strip()]
    m = HDR.match(L[0])
    if not m: return None
    mods = [int(x[1:]) for x in m[1].split('x')]
    D = {}
    for l in L[1:]:
        t = l.split(); D[tuple(int(x) % mods[i] for i, x in enumerate(t[:-1]))] = 1 if t[-1] == '+' else -1
    return mods, int(m[2]), int(m[3]), int(m[4]), D
def factor(n):
    f = {}; d = 2
    while d*d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def ordmod(p, w):
    if w == 1: return 1
    k, x = 1, p % w
    while x != 1: x = x*p % w; k += 1
    return k
def phi(w): return sum(1 for j in range(1, w+1) if math.gcd(j, w) == 1)
def sc(p, w):  # -1 in <p> mod w
    if w <= 2: return True
    x = 1
    for _ in range(ordmod(p, w)):
        if x == w-1: return True
        x = x*p % w
    return False
def nprimes(p, w): return phi(w)//ordmod(p, w)
def cyclo(w):  # Phi_w as integer coefficient list, low degree first
    from functools import reduce
    # x^w - 1 = prod_{d|w} Phi_d
    P = {}
    for d in range(1, w+1):
        if w % d: continue
        num = [-1] + [0]*(d-1) + [1]
        for e in range(1, d):
            if d % e == 0: num = polydiv(num, P[e])
        P[d] = num
    return P[w]
def polydiv(a, b):  # exact division over Z, b monic
    a = a[:]; q = [0]*(len(a)-len(b)+1)
    for i in range(len(a)-len(b), -1, -1):
        c = a[i+len(b)-1]; q[i] = c
        for j in range(len(b)): a[i+j] -= c*b[j]
    assert all(x == 0 for x in a[:len(b)-1])
    return q
def divisible(E, w, p):  # E: list of length w (coefficients of x^r); is E(zeta_w) in p Z[zeta_w]?
    Phi = cyclo(w); a = [x % p for x in E]; dg = len(Phi)-1
    for i in range(len(a)-1, dg-1, -1):
        c = a[i] % p
        if c:
            for j in range(len(Phi)): a[i-dg+j] = (a[i-dg+j] - c*Phi[j]) % p
    return all(x % p == 0 for x in a[:dg])
def main():
    odir = os.path.join(WT, 'objects'); stats = {}
    for fn in sorted(os.listdir(odir), key=lambda s: (len(s), s)):
        if not re.match(r'O\d+\.txt$', fn): continue
        r = load(os.path.join(odir, fn))
        if r is None: continue
        mods, v, k, lam, D = r; n = k - lam
        if n <= 1: continue
        f = factor(n)
        if len(f) != 1: continue
        p, e2 = next(iter(f.items()))
        if e2 % 2 or v % p: continue
        # split
        pe = [p**factor(m).get(p, 0) for m in mods]; rest = [m//q for m, q in zip(mods, pe)]
        Um = [q for q in pe if q > 1]; Vm = [x for x in rest if x > 1]
        if not Vm: continue
        Vel = list(itertools.product(*[range(m) for m in Vm]))
        slices = {}
        X0 = {x: 0 for x in Vel}
        for g, s in D.items():
            u = tuple(g[i] % pe[i] for i in range(len(mods)) if pe[i] > 1)
            x = tuple(g[i] % rest[i] for i in range(len(mods)) if rest[i] > 1)
            slices.setdefault(u, {}); slices[u][x] = s; X0[x] += s
        expV = math.lcm(*Vm)
        viol = 0; tested = 0; mono = 0; nondiv_sc = 0
        m3_hyp = True
        for w in sorted({w for w in range(2, expV+1) if expV % w == 0}):
            two = (not sc(p, w)) and nprimes(p, w) == 2
            if not sc(p, w) and not (two and phi(w)*n > len(Vel)*min(len(Vel), k)): m3_hyp = False
            if not two: continue
            # characters of exact order w: exponent tuples
            for a in itertools.product(*[range(m) for m in Vm]):
                order = math.lcm(*[m//math.gcd(ai, m) for ai, m in zip(a, Vm)])
                if order != w: continue
                # contraction of X0 to Z_w via x -> sum a_i x_i (w/m_i)
                E = [0]*w
                for x in Vel: E[sum(ai*xi*(w//m) for ai, xi, m in zip(a, x, Vm)) % w] += X0[x]
                dv = divisible(E, w, p)
                vals = []
                for u, sl in slices.items():
                    z = sum(s*cmath.exp(2j*math.pi*sum(ai*xi/m for ai, xi, m in zip(a, x, Vm))) for x, s in sl.items())
                    vals.append(abs(z))
                nz = sum(1 for z in vals if z > 1e-7)
                tested += 1
                if nz == 1: mono += 1
                if not dv and nz != 1: viol += 1
        fibre_ok = all(X0[x] % p == 0 for x in Vel)
        tag = f'{fn[:-4]} {mods} ({v},{k},{lam}) p={p} U={Um} V={Vm}: two-prime chars tested {tested}, monomial {mono}, M1 violations {viol}; M3 hypothesis {m3_hyp}, all fibre sums = 0 mod p: {fibre_ok}'
        if viol or (m3_hyp and not fibre_ok) or tested: print(tag)
        stats['sets'] = stats.get('sets', 0) + 1
        stats['tested'] = stats.get('tested', 0) + (1 if tested else 0)
        stats['viol'] = stats.get('viol', 0) + viol
        stats['m3'] = stats.get('m3', 0) + (1 if m3_hyp else 0)
        stats['m3bad'] = stats.get('m3bad', 0) + (1 if m3_hyp and not fibre_ok else 0)
        stats['fibre_bad'] = stats.get('fibre_bad', 0) + (0 if fibre_ok else 1)
    print(stats)
main()
