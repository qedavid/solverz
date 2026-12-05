# Own exact re-check of every rigid-quotient kill (rigid_kills.tsv, t = 13's Z_20479), no code from scratch/.
# For Z_N (N | w): levels d | N, d > 1; r_d = phi(d)/ord_d(2). Rigid level: r_d = 1, or r_d = 2 and the quadratic
# field fixed by <2> is real, or imaginary Q(sqrt(D*)) with no (x + y sqrt(D*))/2, y != 0, x = y mod 2, of norm 4^t.
# Then chi(f) = eps_d 2^t on every primitive chi of order d, and N f(x) = S + 2^t sum_d eps_d c_d(x), c_d(x) =
# sum_{e | gcd(d, x)} mu(d/e) e. Tests: integrality, 0 <= (X +- W)/2 <= w/N, X = W mod 2.
import sys, math, itertools
sys.path.insert(0, '.')
import lowprio
from r136nt import factor, mult_order, divisors_from, jacobi
def mu(n):
    f = factor(n) if n > 1 else {}
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)
def phi(n):
    r = 1
    for p, e in (factor(n) if n > 1 else {}).items(): r *= (p - 1) * p ** (e - 1)
    return r
def c(d, x):
    g = math.gcd(d, x)
    return sum(mu(d // e) * e for e in divisors_from(factor(g)) if g % e == 0) if g > 1 else mu(d)
def level(d, t):
    r = phi(d) // mult_order(2, d)
    if r == 1: return "rigid", "r=1"
    if r > 2: return "free", f"r={r}"
    ps = list(factor(d))
    S = [S for k in range(1, len(ps) + 1) for S in itertools.combinations(ps, k) if math.prod(jacobi(2, p) for p in S) == 1]
    assert len(S) == 1
    Dst = math.prod(p if p % 4 == 1 else -p for p in S[0])
    if Dst > 0: return "rigid", f"real Q(sqrt({Dst}))"
    A = -Dst; B = 4 ** (t + 1); y = 1
    while A * y * y <= B:
        x2 = B - A * y * y; x = math.isqrt(x2)
        if x * x == x2 and (x - y) % 2 == 0: return "free", f"Q(sqrt({Dst})) y={y}"
        y += 1
    return "rigid", f"imag Q(sqrt({Dst})) no norm-4^t element but +-2^t"
def run(v, k, lam, t, N):
    w = v // 2; n = 4 ** t; m = lam // 2
    assert lam % 2 == 0 and (n - 1) % m == 0 and k == n + 2 * m and w == n * (n - 1) // (4 * m) + n + m and w % N == 0
    fN = factor(N); ds = [d for d in divisors_from(fN) if d > 1]; gs = divisors_from(fN); kap = w // N
    kinds = [level(d, t) for d in ds]
    if any(kd[0] != "rigid" for kd in kinds): return f"NOT RIGID {list(zip(ds, kinds))}"
    C = {(d, g): c(d, g) for d in ds for g in gs}
    def funcs(S):
        out = []
        for eps in itertools.product((1, -1), repeat=len(ds)):
            vals = []
            for g in gs:
                num = S + 2 ** t * sum(e * C[(d, g)] for e, d in zip(eps, ds))
                if num % N: break
                vals.append(num // N)
            else: out.append(vals)
        return out
    Ws = [f for f in funcs(2 ** t) if all(abs(x) <= kap for x in f)]
    Xs = [f for f in funcs(k) if all(0 <= x <= 2 * kap for x in f)]
    pairs = sum(1 for X in Xs for W in Ws if all((x - y) % 2 == 0 and 0 <= (x + y) // 2 <= kap and 0 <= (x - y) // 2 <= kap
                                                for x, y in zip(X, W)))
    return f"levels {len(ds)} rigid; W {len(Ws)} X {len(Xs)} pairs {pairs}"
rows = [l.split("\t") for l in open(sys.argv[1]).read().splitlines() if l.strip()]
rows.append(["279620266", "111848106", "44739242", "13", "20479", "20479", "", "t=13 kill"])
for r in rows:
    v, k, lam, t, Nmax, N = map(int, r[:6])
    print(v, k, lam, t, "N'=", N, factor(N), "|", run(v, k, lam, t, N), "| table:", r[6], flush=True)
