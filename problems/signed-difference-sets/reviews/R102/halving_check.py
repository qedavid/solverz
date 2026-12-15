# Item 2: the halved contraction of a (16,6,2) DS on Z4xZ4 through H = Z4 (c = 4): does it meet
# Lemma contraction's support bound for the halved parameters k' = (k+lam)/4, lam' = lam/2?
import itertools
G = [(x, y) for x in range(4) for y in range(4)]
best = None
for D in itertools.combinations(G, 6):
    S = set(D)
    ok = True
    for g in G:
        if g == (0, 0): continue
        cnt = sum(((a[0] + g[0]) % 4, (a[1] + g[1]) % 4) in S for a in D)
        if cnt != 2: ok = False; break
    if not ok: continue
    for (alpha, beta) in [(1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, 3)]:
        a = [0] * 4  # contraction to Z4 via (x,y) -> alpha x + beta y
        for (x, y) in D: a[(alpha * x + beta * y) % 4] += 1
        if any((a[h] - a[(h + 2) % 4]) % 2 for h in range(4)): continue
        W = [a[0] + a[2], a[1] + a[3]]
        Z = [w // 2 for w in W]
        k, lam, c = 6, 2, 4
        kp, lp = (k + lam) // 4, lam // 2
        sq = sum(z * z for z in Z); cor = Z[0] * Z[1] * 2
        print("D", D, "a", a, "Z", Z, "sumZ2", sq, "=?", kp + lp * (c - 1), "corr", cor, "=?", lp * c,
              "sum|Z|", sum(abs(z) for z in Z), "k'", kp, "k/2", k // 2)
        best = True
        break
    if best: break
