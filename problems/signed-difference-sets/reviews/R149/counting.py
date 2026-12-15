"""R145: Appendix A.1 (counting conditions), recomputed with own code.

1. Theorem planar: the arithmetic of the case v = 343, d = 19, and a brute-force test of the statement on Singer sets.
2. Theorem pdsconverse / Corollary fullweight: all signed sets (v, v-1, lam) with D(0) = 0 on the abelian groups of
   order <= 17 (2^(v-1) sign patterns each).
3. Proposition exp27: arithmetic.
4. Theorem twotorsion: arithmetic, the pairs (w, M), the character equation.
Usage: python counting.py
"""
import itertools
import math
import numpy as np


def xcorr(a, b):
    c = np.fft.ifftn(np.fft.fftn(a) * np.conj(np.fft.fftn(b))).real
    return np.rint(c).astype(np.int64)


def groups(v):
    """Abelian groups of order v as tuples of prime-power cyclic factors."""
    def parts(n, mx):
        if n == 0:
            yield ()
            return
        for i in range(min(n, mx), 0, -1):
            for r in parts(n - i, i):
                yield (i,) + r
    fac = {}
    m, p = v, 2
    while m > 1:
        while m % p == 0:
            fac[p] = fac.get(p, 0) + 1
            m //= p
        p += 1
    per = [[tuple(p ** e for e in pt) for pt in parts(e, e)] for p, e in fac.items()]
    for combo in itertools.product(*per):
        yield tuple(x for c in combo for x in c)


print("== 1. planar zero sets")
v, d = 343, 19
print(" d(d-1) = v-1:", d * (d - 1) == v - 1, " 3 | d:", d % 3 == 0, " gcd(v, d-1):", math.gcd(v, d - 1))
for e in (7, 49, 343):
    pw3 = {pow(3, f, e) for f in range(e)}
    j = next(j for j in range(1, 400) if pow(2, 3 * j, e) == 1 and math.gcd(pow(2, j, e) - 1, 7) == 1)
    print(f" exp {e}: 2 a power of 3: {2 % e in pw3}; sigma = 2^{j} = {pow(2, j, e)}, sigma^3 = 1, sigma - 1 prime to 7")
# k and lambda of the signed set: k = v - d, s^2 = k + lam (v-1)
k = v - d
for lam in range(-k, k + 1):
    s2 = k + lam * (v - 1)
    if s2 >= 0 and math.isqrt(s2) ** 2 == s2 and lam % 2 == 0 and (k - math.isqrt(s2)) % 2 == 0:
        print(f" admissible (v,k,lam) = ({v},{k},{lam}), s = {math.isqrt(s2)}, n = {k - lam}")
# the statement on planar difference sets Z in Z_v, v = q^2+q+1: when does a 2^j of order 3 without fixed points
# exist with 3 not dividing d = q+1 and 2 in M(q, v)?  (the theorem then says: no planar set; Singer sets exist for
# prime powers q, so the hypotheses must fail there)
def in_M(t, n, e):
    for q in range(2, n + 1):
        if n % q == 0 and all(q % r for r in range(2, q)):
            if t % e not in {pow(q, f, e) for f in range(e)}:
                return False
    return True
hits = []
for q in range(2, 200):
    vv = q * q + q + 1
    dd = q + 1
    if vv % 2 == 0 or dd % 3 == 0 or not in_M(2, q, vv):
        continue
    for j in range(1, vv):
        t = pow(2, j, vv)
        if pow(t, 3, vv) == 1 and math.gcd(t - 1, vv) == 1:
            hits.append(q)
            break
print(" orders q < 200 with the hypotheses in Z_(q^2+q+1):", hits)

print("== 2. k = v-1: E = -E, the partial difference set, Corollary fullweight")
for v in range(3, 18):
    for dims in groups(v):
        idx = list(itertools.product(*[range(m) for m in dims]))
        nz = idx[1:]
        found = {}
        for bits in range(1 << (v - 1)):
            D = np.ones(dims, dtype=np.int64)
            D[idx[0]] = 0
            for i, x in enumerate(nz):
                if bits >> i & 1:
                    D[x] = -1
            c = xcorr(D, D)
            flat = c.flatten()
            if not (flat[1:] == flat[1]).all():
                continue
            lam = int(flat[1])
            E = (D == -1).astype(np.int64)
            neg = tuple(np.array([(-np.arange(m)) % m for m in dims][i]) for i in range(len(dims)))
            Eneg = E[np.ix_(*neg)]
            sym = np.array_equal(E, Eneg)
            t = int(E.sum())
            st = found.setdefault(lam, dict(n=0, sym=0, pds=0, ts=set()))
            st["n"] += 1
            st["sym"] += sym
            st["ts"].add(t)
            if (lam - v + 2) % 4 == 0:
                muP = t + (lam - v + 2) // 4
                N = xcorr(E, E).flatten()
                Ef = E.flatten()
                ok = sym and all(N[i] == (muP - 1 if Ef[i] else muP) for i in range(1, v))
                st["pds"] += ok
        for lam, st in sorted(found.items()):
            cong = (lam - v + 2) % 4 == 0
            # Corollary fullweight's hypothesis
            ts = [t for t in range(v + 1) if (v - 1 - 2 * t) ** 2 == (v - 1) * (1 + lam)]
            hyp = v % 2 == 1 and cong and all(((lam - v + 2 + 4 * t) // 4) % 2 == 1 and 2 * t != v - 1 for t in ts)
            print(f" {dims} lam={lam}: {st['n']} sets, E=-E in {st['sym']}, lam=v-2 mod 4: {cong}"
                  + (f", PDS (v,|E|,mu-1,mu) in {st['pds']}" if cong else "")
                  + f", |E| in {sorted(st['ts'])}, Cor. fullweight hypothesis: {hyp}"
                  + ("  <-- VIOLATION" if (cong and (st['sym'] != st['n'] or st['pds'] != st['n'])) or hyp else ""))
# which (v, v-1, lam), v odd <= 400, does Corollary fullweight exclude, and does AJMP exclude the same?
ex = []
for v in range(3, 400, 2):
    for lam in range(-(v - 1), v):
        if (lam - v + 2) % 4:
            continue
        s2 = (v - 1) * (1 + lam)
        if s2 < 0 or math.isqrt(s2) ** 2 != s2:
            continue
        ts = [t for t in range(v + 1) if (v - 1 - 2 * t) ** 2 == s2]
        if not ts:
            continue
        hyp = all(((lam - v + 2 + 4 * t) // 4) % 2 == 1 and 2 * t != v - 1 for t in ts)
        paley = any(2 * t == v - 1 for t in ts)
        triv = any(t in (0, v - 1) for t in ts)
        p243 = v == 243 and any(t in (22, 220) for t in ts)
        ajmp_allows = paley or triv or p243
        ex.append((v, lam, ts, hyp, ajmp_allows))
print(" v odd < 400, lam = v-2 mod 4, s^2 a square with integer t:", len(ex), "parameter sets;",
      "excluded by Cor. fullweight:", sum(e[3] for e in ex), "; excluded by AJMP + Thm pdsconverse:",
      sum(not e[4] for e in ex))
print(" excluded by AJMP but not by the corollary:", [(e[0], e[1], e[2]) for e in ex if not e[4] and not e[3]][:20])
print(" excluded by the corollary but allowed by AJMP:", [(e[0], e[1], e[2]) for e in ex if e[4] and e[3]][:20])

print("== 3. (243, 242, 161)")
v, k, lam = 243, 242, 161
s = math.isqrt(k + lam * (v - 1))
t = (v - 1 - s) // 2
print(" s =", s, s * s == k + lam * (v - 1), " |E| =", t, " beta/4 =", (lam - v + 2 + 4 * t) // 4,
      " 2 primitive mod 9, 27:", len({pow(2, i, 9) for i in range(6)}) == 6, len({pow(2, i, 27) for i in range(18)}) == 18)
t2 = (v - 1 + s) // 2
print(" other sign: |E| =", t2, " beta/4 =", (lam - v + 2 + 4 * t2) // 4)

print("== 4. (256, 246, 182)")
v, k, lam = 256, 246, 182
s = math.isqrt(k + lam * (v - 1))
print(" s =", s, s * s == k + lam * (v - 1), " d =", v - k, " k- =", (k - s) // 2, " mu' =", v - 2 * s + lam)
sol = set()
for w in range(0, 11):
    R = 16 * w - w * w
    # all multisets of 15 coset counts z_C in [0, 15] with sum w and square sum R (direct enumeration)
    def rec(left, mx, n, sq):
        if n == 0:
            if left == 0 and sq == R:
                yield ()
            return
        for z in range(min(left, mx), -1, -1):
            if sq + z * z > R:
                continue
            for r in rec(left - z, z, n - 1, sq + z * z):
                yield (z,) + r
    for zs in rec(w, 15, 15, 0):
        sol.add((w, zs))
print(" (w, sorted z_C over the 15 cosets) with sum w and square sum 16w - w^2:", sorted(sol))
print(" inequality route: (w, M) with M^2 <= 16w-w^2 <= min(wM, M^2+(w-M)^2), M <= w <= 10:",
      [(w, M) for w in range(0, 11) for M in range(0, w + 1)
       if M * M <= 16 * w - w * w <= min(w * M, M * M + (w - M) ** 2)])
# case w = M = 8: S a subset of Z_2^4 \ {0}, |S| = 8, y0 != 0 with S^2 + 4S + 2[y0] = 2 + 6E: brute force
E = list(range(16))
cnt = 0
for S in itertools.combinations(range(1, 16), 8):
    ind = [0] * 16
    for x in S:
        ind[x] = 1
    conv = [sum(ind[x] * ind[x ^ g] for x in E) for g in E]
    for y0 in range(1, 16):
        if all(conv[g] + 4 * ind[g] + 2 * (g == y0) == (2 if g == 0 else 0) + 6 for g in E):
            cnt += 1
print(" case w = M = 8: pairs (S, y0) in Z_2^4 satisfying the group ring equation (brute force):", cnt)
