"""R5: Rule D joint facts on every stored set in scope (Sylow p = Z_p^2, n = p^2 m^2, p odd, p !| m, p s.c. mod exp V,
primes of m s.c. mod p): at every coset x and direction w, (eps_w, F_w(., x)) is in options(Delta, x), the congruence holds,
and p*D(u, x) = sum_w F_w(pi_w(u), x) - p*Delta(x)."""
import glob, math, sys, itertools
from joint import options, dirs, proj
from rm_groups import primes_of
WT = sys.argv[1]
def sc(q, mod):  # q self-conjugate mod `mod`: -1 in <q> modulo every prime power of mod (q coprime)
    if mod <= 2: return True
    x, seen = q % mod, set()
    while x not in seen: seen.add(x); x = x * q % mod
    return (mod - 1) in seen
tested = fails = 0
for fn in sorted(glob.glob(WT + "/objects/*.txt")):
    L = open(fn).read().split("\n"); h = L[0].split(); ms = [int(a) for a in h[0][1:].split("xC")]
    v, k, lam = map(int, h[1].strip("()").split(",")); n = k - lam
    for p in primes_of(v):
        if p == 2 or [a % p == 0 for a in ms].count(True) != 2 or any(a % (p * p) == 0 for a in ms): continue
        if n % (p * p): continue
        m = math.isqrt(n // (p * p))
        if m * m * p * p != n or m % p == 0: continue
        Vms = [a // p if a % p == 0 else a for a in ms]; ev = math.lcm(*Vms); N = math.prod(Vms)
        if not sc(p, ev) or not all(sc(q, p) for q in primes_of(m)) if m > 1 else not sc(p, ev): continue
        D = {}
        for l in L[1:]:
            t = l.split()
            if not t: continue
            x = [int(a) for a in t[:-1]]
            Eu = tuple(xi % p for xi, a in zip(x, ms) if a % p == 0)
            vi = 0
            for xi, a in zip(x, Vms): vi = vi * a + xi % a
            D[(Eu, vi)] = 1 if t[-1] == "+" else -1
        s = sum(D.values())
        if s < 0: D = {key: -c for key, c in D.items()}; s = -s
        X0 = [sum(D.get(((a, b), x), 0) for a in range(p) for b in range(p)) for x in range(N)]
        assert all(z % p == 0 for z in X0); Delta = [z // p for z in X0]
        C = k + lam * (p - 1) - (k + lam * (p * p - 1)) // p
        W = dirs(p); pts = [(a, b) for a in range(p) for b in range(p)]
        F = [[[sum(D.get((u, x), 0) for u in pts if proj(p, w, u) == a) for a in range(p)] for x in range(N)] for w in W]
        epsl = []
        for wi in range(len(W)):
            Z = [sum(F[wi][x][a] for x in range(N)) for a in range(p)]
            dev = [z - s // p for z in Z]
            eps = [e for e in (1, -1) if sorted(dev) == sorted([-e * m] * (p - 1) + [-e * m + e * p * m])]
            epsl.append(eps[0] if eps else None)
        ok = None not in epsl and (s - p * m * sum(epsl)) % (p * p) == 0
        for x in range(N):
            opts = set(options(p, m, C, Delta, x))
            for wi in range(len(W)):
                if (epsl[wi], tuple(F[wi][x])) not in opts: ok = False
            for u in pts:
                if p * D.get((u, x), 0) != sum(F[wi][x][proj(p, W[wi], u)] for wi in range(len(W))) - p * Delta[x]: ok = False
        tested += 1; fails += (not ok)
        print(fn.replace("\\", "/").split("/")[-1], ms, (v, k, lam), "p", p, "m", m, "Delta", sorted(Delta), "eps", epsl, "OK" if ok else "FAIL", flush=True)
print("tested", tested, "fails", fails)
