"""Known sets (objects/O*.txt): verify each is an SDS, then on every quotient H = Z_{p^j} x Z_d (coordinate projections,
p^(2b) | n with b >= 1, d coprime to p and p self-conjugate mod d) check every fact C46's proof uses: |Y| <= c,
Y(h+u) = Y(h) mod p^b, (sum Y)^2 = s^2, sum Y^2 = Q0, sum of squared u-coset sums = Q1, coset defects >= 0 summing to
(p-1)n, sum|Y| <= k, sum maxMarked >= k. Also apply the 77 certificates' weight vectors (same p): a passing type check
must come with total >= 0."""
import glob, re, math, itertools, os
from collections import Counter
from rowparse import parse_all, PROB
from exists_control import min_row, self_conj, maxMarked
from check_quotients import factor

W = {}
for r in parse_all(): W.setdefault(r["p"], set()).add(tuple(r["wt"]))
viol = Counter(); ctl = Counter(); nq = 0; nsets = 0; wtries = 0
for f in sorted(glob.glob(PROB + "/objects/O*.txt")):
    L = [l.split() for l in open(f, encoding="utf-8").read().splitlines() if l.strip()]
    m = re.match(r"(\S+) \((\d+),(-?\d+),(-?\d+)\)", " ".join(L[0]))
    ms = [int(x) for x in m.group(1).replace("C", "").split("x")]
    v, k, lam = int(m.group(2)), int(m.group(3)), int(m.group(4))
    D = {tuple(int(t) for t in l[:-1]): (1 if l[-1] == "+" else -1) for l in L[1:]}
    assert math.prod(ms) == v and len(D) == k
    # SDS check
    acc = Counter()
    for x, a in D.items():
        for y, b2 in D.items():
            acc[tuple((y[i] - x[i]) % ms[i] for i in range(len(ms)))] += a * b2
    zero = tuple([0] * len(ms))
    ok = acc[zero] == k and all(acc[g] == lam for g in itertools.product(*[range(mm) for mm in ms]) if g != zero)
    if not ok: viol["not an SDS"] += 1; print("NOT SDS", f); continue
    nsets += 1
    n = k - lam; s = sum(D.values())
    for p, e in factor(n).items():
        b = e // 2
        if b < 1: continue
        for i, mi in enumerate(ms):
            jmax = factor(mi).get(p, 0)
            for j in range(1, jmax + 1):
                # K = Z_d on some coordine l (d | m_l, gcd(d,p)=1, self-conjugate), or K = 1
                Ks = [(None, 1)] + [(l, d) for l, ml in enumerate(ms) for d in range(2, ml + 1)
                                    if ml % d == 0 and d % p and self_conj(p, d) and (l != i or mi % (p ** j * d) == 0)]
                for (l, d) in Ks:
                    nq += 1
                    H = p ** j * d; c = v // H
                    Y = Counter()
                    for x, a in D.items():
                        Y[(x[i] % p ** j, x[l] % d if l is not None else 0)] += a
                    hs = [(a, bb) for a in range(p ** j) for bb in range(d)]
                    u = p ** (j - 1)
                    Q0 = k + lam * (c - 1); Q1 = k + lam * (p * c - 1)
                    if any(abs(Y[h]) > c for h in hs): viol["bound"] += 1
                    if any((Y[((a + u) % p ** j, bb)] - Y[(a, bb)]) % p ** b for a, bb in hs): viol["Ma step"] += 1
                    if any((Y[((a + u) % p ** j, bb)] - Y[(a, bb)]) for a, bb in hs): ctl["nonconstant along u"] += 1
                    if any((Y[((a + u) % p ** j, bb)] - Y[(a, bb)]) % p ** (b + 1) for a, bb in hs): ctl["fails mod p^(b+1)"] += 1
                    if any(dd > 0 for dd in [p * sum(Y[((a + t * u) % p ** j, bb)] ** 2 for t in range(p)) - sum(Y[((a + t * u) % p ** j, bb)] for t in range(p)) ** 2 for a in range(u) for bb in range(d)]): ctl["some coset defect > 0"] += 1
                    if sum(Y[h] for h in hs) ** 2 != s * s: viol["sum"] += 1
                    if sum(Y[h] ** 2 for h in hs) != Q0: viol["Q0"] += 1
                    cos = [[Y[((a + t * u) % p ** j, bb)] for t in range(p)] for a in range(u) for bb in range(d)]
                    if sum(sum(cc) ** 2 for cc in cos) != Q1: viol["Q1"] += 1
                    dfs = [p * sum(y * y for y in cc) - sum(cc) ** 2 for cc in cos]
                    if min(dfs) < 0 or sum(dfs) != (p - 1) * n: viol["defect"] += 1
                    if sum(abs(Y[h]) for h in hs) > k: viol["abs"] += 1
                    if sum(maxMarked(c, Y[h]) for h in hs) < k: viol["marked"] += 1
                    for wt in W.get(p, ()):
                        wtries += 1
                        total = wt[0] * len(cos) + wt[1] * s + wt[2] * Q1 + wt[3] * Q0 + (wt[4] - wt[5]) * k
                        if total < 0:
                            mr = min_row(wt, p, p ** b, c, (p - 1) * n)
                            if mr is not None and mr >= 0: viol["certificate kills a known set"] += 1; print("KILL", f, p, j, d, wt)
print("controls", dict(ctl))
print("sets", nsets, "quotients", nq, "weight tries", wtries, "violations", dict(viol))
