"""Verify C23 certificates (ds, [(p, ., j), ...], q): q = prod p^j, each p^(2j) | n, p not dividing |H|, p self-conjugate
mod lcm(ds); then image coefficients are = t mod q (CRT) in [-c, c], sum +-s, square sum k + lam (c - 1): infeasible."""
import sys, re, random, ast, math
sys.path.insert(0, "."); from hits import hits; from box import feasible; from turyn import selfconj
T, N = sys.argv[1], int(sys.argv[2])
H, _ = hits(T)
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
rows = {}
for line in open(T + "/rows.tsv", encoding="utf-8"):
    if line.startswith("id\t"): continue
    f = line.rstrip("\n").split("\t"); m = KEY.fullmatch(f[1]); rows[f[0]] = (int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")])
cand = sorted((r, b) for r, L in H.items() for a, b in L if a == "C23")
random.seed(5); sample = random.sample(cand, min(N, len(cand))); ok = 0
for r, cert in sample:
    v, k, lam, ms = rows[r]; ds, ps, s_cert = ast.literal_eval(cert); n = k - lam; q = math.prod(p ** j for p, _, j in ps)
    if len(ds) != len(ms):  # cert lists only the non-trivial part? align by divisibility
        pass
    h = math.prod(ds); c = v // h; s2 = k + lam * (v - 1); s = math.isqrt(s2)
    e = math.lcm(*ds)
    pre = (abs(s_cert) == math.isqrt(k + lam * (v - 1)) and all(n % (p ** (2 * j)) == 0 and h % p and selfconj(p, e) for p, _, j in ps)
           and s * s == s2 and h > 1 and v % h == 0)
    Q = k + lam * (c - 1)
    dead = pre and all(not feasible([x for x in range(-c, c + 1) if (x - t) % q == 0], h, S, Q) for t in range(q) for S in {s, -s})
    ok += dead
    if not dead: print("NOT CONFIRMED", r, cert, "pre", pre, flush=True)
print(f"{T}: {len(cand)} C23 certificates, sampled {len(sample)}, confirmed {ok}")
