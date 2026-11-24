"""LMS 2009 Thm 1.3, p = 2: parameter sets (v, k, lam, n = 4^t), v = 2w (w odd), k < v/2, lam(v-1) = k(k-1).
For each, does K3 apply to the cyclic group Z_2 x Z_w (w with exactly two prime factors), and does the
classical self-conjugacy bound on a quotient Z_2 x Z_p^a already kill it (2 sc mod p^a: the image of W on Z_p^a
is +-2^t[g], so the image of D_0 or D_1 has an entry +-2^t... ; we only flag 2 sc mod exp V, the Turyn case)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import factor, sc, phi, mult_order
for t in range(3, 8):
    n = 4 ** t
    for lam in range(1, n):
        if (n * n - n) % lam: continue
        v = (n * n - n) // lam + 2 * n + lam
        k = n + lam
        if v % 4 != 2 or 2 * k >= v: continue
        w = v // 2
        f = factor(w)
        case = '(i)' if lam % 4 == 2 else '(ii)'
        k3 = None
        if len(f) == 2:
            (p, a), (q, b) = f.items()
            ok = sc(2, p ** a) and sc(2, q ** b)
            if ok:
                for i in range(1, a + 1):
                    for j in range(1, b + 1):
                        d = p ** i * q ** j
                        if not (sc(2, d) or phi(d) // mult_order(2, d) == 2): ok = False
            k3 = ok
        print(f't={t} n={n} ({v},{k},{lam}) case {case} w={w}={dict(f)} 2 sc mod w: {sc(2, w)} K3 applies to Z_v: {k3}')
