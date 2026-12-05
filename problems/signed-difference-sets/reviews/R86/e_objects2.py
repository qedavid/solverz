"""Statement E on stored sets: every cyclic quotient ZMod m (m | exp G, m > 2) through all homs
G -> ZMod m (capped), K_old(m) vs K_new(m); for t in K_new \ K_old test
chi_(ut)(F) = eps zeta^(uj) chi_u(F) for all units u with one (eps, j)."""
import glob, re, math, itertools, cmath, collections
import numpy as np
from common import factor, cyc, units, PROB
from a2 import qfree, selfconj

def kgroup(m, n, exempt):
    K = set(units(m))
    for q in factor(n):
        mq = qfree(m, q)
        if exempt and selfconj(q, mq):
            continue
        if mq > 1:
            H = cyc(q, mq); K = {t for t in K if t % mq in H}
    return K

def divisors(x):
    return [d for d in range(1, x + 1) if x % d == 0]

stat = collections.Counter(); cases = []
for path in sorted(glob.glob(str(PROB / "objects" / "O*.txt"))):
    lines = open(path, encoding="utf-8").read().split("\n")
    mm = re.match(r"\s*([C\dx]+)\s+\((\d+),\s*(\d+),\s*(-?\d+)\)", lines[0])
    if not mm:
        continue
    ds = [int(x) for x in re.findall(r"\d+", mm[1])]
    v, k, lam = int(mm[2]), int(mm[3]), int(mm[4]); n = k - lam
    if math.prod(ds) != v or n <= 0:
        continue
    pts = []
    for ln in lines[1:]:
        p = ln.split()
        if len(p) == len(ds) + 1 and p[-1] in "+-":
            pts.append(([int(x) for x in p[:-1]], 1 if p[-1] == "+" else -1))
    if len(pts) != k:
        continue
    e = 1
    for d in ds:
        e = e * d // math.gcd(e, d)
    for m in divisors(e):
        if m <= 2:
            continue
        Ko, Kn = kgroup(m, n, False), kgroup(m, n, True)
        extra = sorted(Kn - Ko)
        if not extra:
            continue
        stat["(object, m) with gain"] += 1
        outside = sorted(set(units(m)) - Kn)
        nontriv = [q for q in factor(n) if not selfconj(q, qfree(m, q))]
        print(path.split("\\")[-1], ds, (v, k, lam), "n", n, "m", m, "|Ko|", len(Ko), "|Kn|", len(Kn), "|U|", len(units(m)), "non-exempt primes", nontriv, flush=True)
        # homs: x -> sum a_i x_i (m / gcd(m, d_i)), a_i mod gcd(m, d_i)
        gs = [math.gcd(m, d) for d in ds]
        homs = list(itertools.product(*[range(g) for g in gs]))
        if len(homs) > 3000:
            homs = homs[:3000]
        us = sorted(units(m))
        zeta = np.exp(2j * np.pi / m)
        for a in homs:
            img = [ai * (m // g) % m for ai, g in zip(a, gs)]
            if math.gcd(math.gcd(*img) if len(img) > 1 else img[0], m) != 1:
                continue      # not onto
            F = np.zeros(m)
            for x, sg in pts:
                F[sum(i * xi for i, xi in zip(img, x)) % m] += sg
            chi = {u: np.sum(F * zeta ** (u * np.arange(m))) for u in range(m)}
            for t in extra + outside[:6]:
                ok = False
                for eps in (1, -1):
                    for j in range(m):
                        if all(abs(chi[u * t % m] - eps * zeta ** (u * j % m) * chi[u]) < 1e-6 for u in us):
                            ok = True; break
                    if ok:
                        break
                tag = "in" if t in Kn else "out"
                stat[(tag, "pass" if ok else "FAIL")] += 1
                if not ok and tag == "in":
                    cases.append((path, m, t, a))
print(dict(stat))
for c in cases[:20]:
    print("FAIL", c)
