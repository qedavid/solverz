# Independent recheck of Angle 2's B1 on G = Z2 x Z3^2 x H, |H| = r (H = Z_r or any group of order r prime to 6 on which
# 2 and 3 are s.c.). Y on H: b + eps*m[w1] (C54), order-2 channel X = sig*m[w0] (C53, rigid). Halves (Y +- X)/2 over each h.
# Each half is an E-coset: sum 3*Delta with |sum| <= 9 and A1 weights; need sum N = 4n', sum Delta^2 = n'+lam, k = sum weights.
import math, itertools
TAB = {0: (0, 2, 3, 4), 1: (1, 2, 3, 4), 2: (1,), 3: (0,)}
def sums(lst):
    cur = {0}
    for S in lst: cur = {a + b for a in cur for b in S}
    return cur
def row(name, r, v, k, lam):
    n = k - lam; m = math.isqrt(n); assert m * m == n and v == 18 * r
    S2 = n + lam * v; s = math.isqrt(S2); assert s * s == S2
    n1 = n // 9; out = []
    for s_ in (s, -s):
        for eps in (1, -1):
            if (s_ - eps * m) % r: continue
            b = (s_ - eps * m) // r
            for same in (True, False):
                for sig in (1, -1):
                    Y = {"w1": b + eps * m, "w0": b, "o": b}; X = {"w1": 0, "w0": sig * m, "o": 0}
                    if same: Y = {"w1": b + eps * m, "o": b}; X = {"w1": sig * m, "o": 0}
                    mult = {"w1": 1, "w0": 1, "o": r - (1 if same else 2)}
                    halves = []
                    ok = True
                    for key in Y:
                        for h in ((Y[key] + X[key]), (Y[key] - X[key])):
                            if h % 2 or (h // 2) % 3 or abs(h // 2) > 9: ok = False
                            halves += [h // 6] * mult[key] if h % 2 == 0 and (h // 2) % 3 == 0 else []
                    if not ok: out.append((s_, eps, b, "same" if same else "diff", sig, "half not 3*Delta or |sum|>9")); continue
                    d2 = sum(d * d for d in halves)
                    Ns = sums([TAB[abs(d)] for d in halves])
                    res = ("sumD2=%d (need %d)" % (d2, n1 + lam), "4n'=%d %s" % (4 * n1, "reachable" if 4 * n1 in Ns else "NOT reachable"),
                           "sum N range %s" % (sorted(Ns)[:3] + ['..'] + sorted(Ns)[-2:] if len(Ns) > 5 else sorted(Ns)))
                    out.append((s_, eps, b, "same" if same else "diff", sig, res))
    print("==", name, (v, k, lam), "r", r, "m", m, "s", s)
    for o in out: print("  ", o)
for a in [("N1577 ctl", 5, 90, 42, 6), ("N1583 ctl", 5, 90, 50, 14), ("N1587", 5, 90, 68, 32), ("N25197", 17, 306, 186, 42),
          ("N25249", 17, 306, 264, 120), ("N57375", 25, 450, 186, 42), ("N57391", 25, 450, 202, 58), ("N57503", 25, 450, 328, 184)]:
    row(*a)
