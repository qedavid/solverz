"""For CW hits with gcd(n, k) = 1: is the hit explained by the multiplier theorem (AGZ 2021 Thm 4.1 = our C9) plus
orbit sizes alone, i.e. no disjoint P, N unions of M-orbits with |P| = (k+s)/2, |N| = (k-s)/2?"""
import sys, re, math, collections
sys.path.insert(0, "."); from hits import hits; from orbsearch import c9
H, _ = hits(sys.argv[1])
def orbit_sizes(n, M):
    seen, out = set(), []
    for x in range(n):
        if x in seen: continue
        o = {t * x % n for t in M}; seen |= o; out.append(len(o))
    return out
def feasible(sizes, A, B):
    S = {(0, 0)}
    for z in sizes:
        S |= {(a + z, b) for a, b in S if a + z <= A} | {(a, b + z) for a, b in S if b + z <= B}
    return (A, B) in S
c = collections.Counter(); expl = []
for r, L in H.items():
    rules = {a for a, b in L}
    n, s = map(int, re.findall(r"\d+", r)); k = s * s
    if math.gcd(n, k) != 1: c["gcd>1"] += 1; continue
    sz = orbit_sizes(n, c9([n], k))
    ok = feasible(sz, (k + s) // 2, (k - s) // 2)
    c[("orbit-count kills" if not ok else "needs more", "C91" if rules & {"C91S", "C91L0"} else "other")] += 1
    if not ok: expl.append(r)
print(c); print(sorted(expl, key=lambda r: tuple(map(int, re.findall(r'\d+', r))))[:12])
