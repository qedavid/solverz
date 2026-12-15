"""Verify C5/C13/C14 certificates (p, j, ds) of a target with own code: p prime, p^(2j) | n, p not dividing |H|,
p self-conjugate mod exp(H) = lcm(ds), each d_i | m_i, and no multiset of |H| values = t mod p^j in [lo, c]
(lo = -c, the SDS form the rules use) with sum +-s and square sum k + lam (c - 1)."""
import sys, re, random, ast, math
sys.path.insert(0, "."); from hits import hits; from box import feasible; from turyn import selfconj; from fac import factorint
T, N = sys.argv[1], int(sys.argv[2])
H, _ = hits(T)
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
rows = {}
for line in open(T + "/rows.tsv", encoding="utf-8"):
    if line.startswith("id\t"): continue
    f = line.rstrip("\n").split("\t"); m = KEY.fullmatch(f[1]); rows[f[0]] = (int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")])
cand = sorted((r, a, b) for r, L in H.items() for a, b in L if a in ("C5", "C13", "C14"))
random.seed(11); sample = random.sample(cand, min(N, len(cand)))
ok = bad = 0
for r, rule, cert in sample:
    v, k, lam, ms = rows[r]; p, j, ds = ast.literal_eval(cert); n = k - lam
    h = math.prod(ds); c = v // h; q = p ** j; s2 = k + lam * (v - 1); s = math.isqrt(s2)
    pre = (len(factorint(p)) == 1 and factorint(p).get(p) == 1 and n % (q * q) == 0 and h % p and h > 1
           and all(mi % di == 0 for mi, di in zip(ms, ds)) and len(ds) == len(ms) and selfconj(p, math.lcm(*ds)) and s * s == s2)
    Q = k + lam * (c - 1)
    dead = pre and all(not feasible([x for x in range(-c, c + 1) if (x - t) % q == 0], h, S, Q) for t in range(q) for S in {s, -s})
    if dead: ok += 1
    else: bad += 1; print("NOT CONFIRMED", r, rule, cert, "pre", pre, flush=True)
print(f"{T}: {len(cand)} C5/C13/C14 certificates, sampled {len(sample)}, confirmed {ok}, not confirmed {bad}")
