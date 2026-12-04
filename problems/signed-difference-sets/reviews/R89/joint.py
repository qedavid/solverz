"""R5 refuter: independent re-implementation of Rule D's joined-column check (w19/r85 ruled_x0.py, weaveD2.py,
vecmirror.py). Facts used (C85): X_0 = p*Delta on V; for each of the p+1 lines through 0 of E = Z_p^2, the image
F_w(a, x) = sum_{u: pi_w(u) = a} D(u, x) has columns constant mod p, |entries| <= p, column sum p*Delta(x); the line image
Z_w = s/p - eps*m + eps*p*m[j_w], so per direction sum_x e_x(j_w) = eps(p-1)m with e = F - Delta, total cost
sum (F - Delta)^2 = C; s = p*m*sum eps (mod p^2). Joint: p*D(u, x0) = sum_w F_w(pi_w(u), x0) - p*Delta(x0) in {0, +-p}.
All solutions are counted (cap), and at each leaf f = D(., x0) is rebuilt and its projections compared with the columns."""
import itertools
def cols(p, d):
    out = []
    for r in range(p):
        vals = [z for z in range(-p, p + 1) if (z - r) % p == 0]
        for c in itertools.product(vals, repeat=p):
            if sum(c) == p * d: out.append(c)
    return out
def gc_pairs(p, d):  # (excess at one position, column cost)
    return {(c[a] - d, sum((z - d) ** 2 for z in c)) for c in cols(p, d) for a in range(p)}
def reach(p, ds, C):
    S = {(0, 0)}
    for d in ds:
        T = gc_pairs(p, d); S = {(g + h, c + e) for (g, c) in S for (h, e) in T if c + e <= C}
    return S
def dirs(p): return [(0, 1)] + [(1, j) for j in range(p)]
def proj(p, w, u): return (u[0] * w[1] - u[1] * w[0]) % p
def options(p, m, C, Delta, x0):
    d1 = Delta[x0]; R = reach(p, [Delta[x] for x in range(len(Delta)) if x != x0], C); out = []
    for c in cols(p, d1):
        cost = sum((z - d1) ** 2 for z in c)
        for eps in (1, -1):
            if any((eps * (p - 1) * m - (c[a] - d1), C - cost) in R for a in range(p)): out.append((eps, c))
    return out
def joint(p, m, C, t, Delta, x0, cap=10**8, want=10**6):
    d1 = Delta[x0]; opts = options(p, m, C, Delta, x0); W = dirs(p)
    pts = [(a, b) for a in range(p) for b in range(p)]
    P = [[proj(p, w, u) for u in pts] for w in W]
    lo = min(min(c) for _, c in opts) if opts else 0; hi = max(max(c) for _, c in opts) if opts else 0
    sols, nodes = [], [0]
    def rec(i, acc, S, chosen):
        nodes[0] += 1
        if nodes[0] > cap or len(sols) >= want: return
        if i == len(W):
            if (t - p * m * S) % (p * p): return
            f = [(acc[q] - p * d1) for q in range(len(pts))]
            if any(z not in (-p, 0, p) for z in f): return
            f = [z // p for z in f]
            for w_i, (eps, c) in enumerate(chosen):  # projections of f must equal the chosen columns
                pr = [0] * p
                for q in range(len(pts)): pr[P[w_i][q]] += f[q]
                assert tuple(pr) == c, "projection mismatch"
            sols.append((tuple(chosen), tuple(f))); return
        r = len(W) - i - 1
        for eps, c in opts:
            new = [acc[q] + c[P[i][q]] for q in range(len(pts))]
            if all(p * d1 - p - r * hi <= z <= p * d1 + p - r * lo for z in new):
                rec(i + 1, new, S + eps, chosen + [(eps, c)])
    rec(0, [0] * len(pts), 0, [])
    return len(opts), sols, nodes[0], nodes[0] > cap
