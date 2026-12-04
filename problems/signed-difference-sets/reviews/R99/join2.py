"""Independent check of the C102 join on Z_v -> Z_m (m = v/2 odd, t = 2).
c: m -> [-2,2], c(2x) = c(x), sum c = S (S^2 = k + lam(v-1)), sum c^2 = n + 2 lam, corr(h != 0) = 2 lam.
X: m -> [-2,2], X(2x) = X(x), sum X = r (r^2 = n), sum X^2 = n, corr = 0.
Signs fixed (columns test is sign-invariant). Join: some c, X, gamma with every column
(c(y) +- X(y+gamma))/2 in {-1,0,1} and sum max(|c|,|X|) = k.
Usage: python join2.py v k lam [nosym]   (nosym: also allow -S, -r explicitly)."""
import sys, math
v, k, lam = map(int, sys.argv[1:4])
m = v // 2; n = k - lam
S = math.isqrt(k + lam * (v - 1)); r = math.isqrt(n)
assert S * S == k + lam * (v - 1) and r * r == n and m % 2 == 1 and math.gcd(m, n) == 1
seen, orbs = set(), []
for y in range(m):
    if y in seen: continue
    o, z = [], y
    while z not in seen:
        seen.add(z); o.append(z); z = 2 * z % m
    orbs.append(o)
orbs.sort(key=len, reverse=True)
sizes = [len(o) for o in orbs]
suffix = [sum(sizes[i:]) for i in range(len(sizes) + 1)]
print("m", m, "orbit sizes", sizes)

def search(tsum, tsq, tcorr):
    out = []
    def rec(i, rs, rq, vals):
        R = suffix[i]
        if rq < 0 or rq > 4 * R or abs(rs) > 2 * R or rs * rs > R * rq: return
        if i == len(orbs):
            if rs or rq: return
            f = [0] * m
            for o, c in zip(orbs, vals):
                for y in o: f[y] = c
            for h in range(1, m):
                if sum(f[y] * f[(y + h) % m] for y in range(m)) != tcorr: return
            out.append(f); return
        L = sizes[i]
        for c in (-2, -1, 0, 1, 2):
            rec(i + 1, rs - L * c, rq - L * c * c, vals + [c])
    rec(0, tsum, tsq, [])
    return out

Lc = search(S, n + 2 * lam, 2 * lam)
Lx = search(r, n, 0)
print("contractions", len(Lc), "channels", len(Lx))
def colok(a, b): return (a + b) % 2 == 0 and abs(a + b) <= 2 and abs(a - b) <= 2
hits = []
for ci, c in enumerate(Lc):
    for xi, X in enumerate(Lx):
        for g in range(m):
            if all(colok(c[y], X[(y + g) % m]) for y in range(m)) and \
               sum(max(abs(c[y]), abs(X[(y + g) % m])) for y in range(m)) == k:
                hits.append((ci, xi, g))
print("join hits", len(hits), hits[:5])
# columns only (ignore count), for information
colonly = sum(1 for c in Lc for X in Lx for g in range(m) if all(colok(c[y], X[(y + g) % m]) for y in range(m)))
print("pairs passing columns only", colonly)
