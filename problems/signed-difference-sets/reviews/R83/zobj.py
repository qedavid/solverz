# Positive control for Z1 on stored sets: every object with n = q^2 (q prime), gcd(v, q) = 1, a quotient U x Z_r
# (r = 3 with q = 1 mod 3, or r = 3 mod 4 prime with q of order (r-1)/2 mod r; U the largest quotient of the 2-part of
# exponent <= 2, or <= 4 when q = 3 mod 4). Checks: some translate of the image is q-fixed with U-part b + eps*q*[u = 0];
# every channel (psi != 1) is in eps*L, W - c in delta*L, r | b iff delta = eps.
import sys, os, glob, math, itertools
sys.path.insert(0, os.path.dirname(__file__))
from objcheck import load
from zcheck import Llist, re_psi
from xcore import primes

def two_part_quot(grp, cap):
    return [t for t in (max([2 ** i for i in range(0, 4) if o % (2 ** i) == 0 and 2 ** i <= cap]) for o in grp) if t > 1]

def main():
    for fn in sorted(glob.glob(os.path.join(os.path.dirname(__file__), "../../../objects/O*.txt"))):
        grp, v, k, lam, Dd = load(fn)
        n = k - lam; q = math.isqrt(n)
        if n < 4 or q * q != n or primes(q) != [q] or math.gcd(v, q) != 1: continue
        s = math.isqrt(n + lam * v); assert s * s == n + lam * v
        for r in (3, 7, 11, 19, 23):
            if v % r: continue
            h = (r - 1) // 2
            ordq = next(i for i in range(1, r) if pow(q, i, r) == 1)
            if ordq != h: continue
            cap = 4 if q % 4 == 3 else 2
            U = two_part_quot(grp, cap)
            if not U: continue
            u = math.prod(U)
            # map G -> U x Z_r: coordinates; U from the factors with 2-power t (x mod t), Z_r via a CRT-free linear map
            facs = [max([2 ** i for i in range(0, 4) if o % (2 ** i) == 0 and 2 ** i <= cap]) for o in grp]
            # Z_r image: pick the first factor divisible by r
            ir = next(i for i, o in enumerate(grp) if o % r == 0)
            def phi(x):
                return tuple(xi % t for xi, t in zip(x, facs) if t > 1), x[ir] % r
            sg = 1 if sum(Dd.values()) == s else -1
            Y0 = {}
            for x, val in Dd.items():
                key = phi(x); Y0[key] = Y0.get(key, 0) + sg * val
            Uel = list(itertools.product(*[range(t) for t in U]))
            L = set(Llist(q, r))
            found = []
            for a in Uel:
                for jr in range(r):
                    Y = {(uu, j): Y0.get((tuple((x + y) % t for x, y, t in zip(uu, a, U)), (j + jr) % r), 0) for uu in Uel for j in range(r)}
                    if any(Y[(tuple((q * x) % t for x, t in zip(uu, U)), (q * j) % r)] != Y[(uu, j)] for uu in Uel for j in range(r)): continue
                    YU = {uu: sum(Y[(uu, j)] for j in range(r)) for uu in Uel}
                    z = tuple(0 for _ in U)
                    others = {YU[uu] for uu in Uel if uu != z}
                    if len(others) != 1: continue
                    b = others.pop(); epsq = YU[z] - b
                    if abs(epsq) != q: continue
                    eps = epsq // q
                    W = [sum(Y[(uu, j)] for uu in Uel) for j in range(r)]
                    dl = [d for d in (1, -1) if (s - d * q) % r == 0]
                    assert len(dl) == 1; delta = dl[0]; c = (s - delta * q) // r
                    okW = tuple(delta * (w - c) for w in W) in L
                    okch = True
                    for ch in Uel:
                        if all(x == 0 for x in ch): continue
                        aps = tuple(sum(re_psi(ch, uu, U) * Y[(uu, j)] for uu in Uel) for j in range(r))
                        if tuple(eps * x for x in aps) not in L: okch = False
                    found.append((a, jr, b, eps, delta, okW, okch, b % r == 0, delta == eps))
            good = [f for f in found if f[5] and f[6] and (f[7] == f[8])]
            print(os.path.basename(fn), grp, (v, k, lam), "q", q, "r", r, "U", U, "centred q-fixed translates", len(found),
                  "all Z1 checks pass", len(good), "r|b" if found and found[0][7] else "r∤b", found[:1])

main()
