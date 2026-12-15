"""R140: check the statements of Sections 2 and 3 on every stored set (objects/, v <= 1300).

Per set D (and -D where the sign of s matters):
  Res 2.2   s^2 = k + lam (v - 1)
  Res 2.5   contraction to each coordinate quotient: autocorrelation n + lam c H, sum s, |a| <= c,
            sum |a| <= k, k - sum |a| even
  (2.3)     (G -+ D)(G -+ D)^(-1) = n + mu' G with mu' = v -+ 2s + lam; (2.4) on the quotients
  Cor 2.11  if gcd(v, n) = 1: the translate with centroid 0 is fixed by every t in M(n, exp G) prime to v
  Cor 2.12  same on each quotient with gcd(|H|, n) = 1
  Thm 3.1 / Cor 3.2  v odd, lam even: every g != 0 an odd number of times a difference of zeros; equality planar
  Thm 3.4   (3.1) and (3.2) for E = 0 and E = the full 2-torsion subgroup, r in [-3, k], for D and -D
  Prop 3.6  k = v - 1, n = 1 mod 4: s = 0 or n = m^2 with m | s
Prints one line per failure and a summary.
"""
import ctypes
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
from sdslib import Group, autocorr, contract, load_objects, quotient_maps  # noqa: E402

try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass

VMAX = 1300
ROOT = os.path.join(os.path.dirname(__file__), "..", "..", "objects")


def primes_of(n: int):
    n = abs(n)
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def mset(n: int, e: int, v: int):
    """Residues t mod e (prime to v) in M(n, e)."""
    ps = primes_of(n)
    out = []
    for t in range(e):
        if math.gcd(t, v) != 1 and e > 1:
            continue
        ok = True
        for p in ps:
            pw, seen, hit = 1 % e, set(), False
            while pw not in seen:
                if pw == t % e:
                    hit = True
                    break
                seen.add(pw)
                pw = pw * p % e
            if not hit:
                ok = False
                break
        if ok:
            out.append(t)
    return out


def centroid_translate(G: Group, D: np.ndarray):
    """The translate D'(x) = D(x + a) with sum D'(x) x = 0 (returns D' or None)."""
    for a in range(G.v):
        Dp = D[G.add[:, a]]
        cen = np.zeros(len(G.mods), dtype=np.int64)
        for x in np.nonzero(Dp)[0]:
            cen = (cen + Dp[x] * G.arr[x]) % np.array(G.mods)
        if not cen.any():
            return Dp
    return None


def fixed_by(G: Group, Dp: np.ndarray, t: int) -> bool:
    # D'^(t) = D' <=> D'(t x) = D'(x)
    return bool(np.all(Dp[G.mul(t)] == Dp))


def two_torsion(G: Group):
    return [x for x in range(G.v) if G.add[x, x] == 0]


def comp_bounds(v, k, lam, s, e, kminus_ok=True):
    mu = v - 2 * s + lam
    km = (k - s) // 2
    lhs1 = km * (km - 1)
    rhs1 = (v - e) * (mu // 4) + 2 * (e - 1) * (mu // 8)
    ok1 = lhs1 <= rhs1
    ok2 = all(2 * r * e * km - v * r * (r + 1) <= 2 * e * (e - 1) * (mu // 8) for r in range(-3, k + 2))
    return ok1, ok2


def main():
    fails = 0
    count = 0
    stats = {"cor211": 0, "cor212": 0, "thm31": 0, "prop36": 0, "quot": 0}
    for fn, G, D, (v, k, lam) in load_objects(ROOT):
        if G.v > VMAX:
            print(f"SKIP {fn} v={G.v}")
            continue
        count += 1
        n = k - lam
        c = autocorr(G, D)
        assert c[0] == k and (G.v == 1 or np.all(c[1:] == lam)), fn
        s = int(D.sum())
        if s * s != k + lam * (v - 1):
            print("FAIL Res2.2", fn); fails += 1
        Gall = np.ones(G.v, dtype=np.int64)
        for sign in (1, -1):
            X = Gall - sign * D
            mu = v - 2 * sign * s + lam
            cx = autocorr(G, X)
            if not (cx[0] == n + mu and np.all(cx[1:] == mu)):
                print("FAIL (2.3)", fn, sign); fails += 1
        # Theorem 3.4 for D and -D
        e2 = len(two_torsion(G))
        for ss in (s, -s):
            for e in sorted({1, e2}):
                ok1, ok2 = comp_bounds(v, k, lam, ss, e)
                if not (ok1 and ok2):
                    print("FAIL Thm3.4", fn, ss, e, ok1, ok2); fails += 1
        # Theorem 3.1 / Corollary 3.2
        if v % 2 == 1 and lam % 2 == 0:
            stats["thm31"] += 1
            Z = (D == 0).astype(np.int64)
            cz = autocorr(G, Z)
            d = int(Z.sum())
            if not np.all(cz[1:] % 2 == 1):
                print("FAIL Thm3.1/Cor3.2 odd", fn); fails += 1
            if d * (d - 1) == v - 1 and not np.all(cz[1:] == 1):
                print("FAIL Cor3.2 planar", fn); fails += 1
        # Prop 3.6
        if k == v - 1 and n > 0 and n % 4 == 1:
            stats["prop36"] += 1
            m = math.isqrt(n)
            if not (s == 0 or (m * m == n and s % m == 0)):
                print("FAIL Prop3.6", fn); fails += 1
        # Corollary 2.11
        if n != 0 and math.gcd(v, n) == 1 and G.v > 1:
            stats["cor211"] += 1
            Dp = centroid_translate(G, D)
            if Dp is None:
                print("FAIL Cor2.11 no centroid translate", fn); fails += 1
            else:
                for t in mset(n, G.exp, v):
                    if not fixed_by(G, Dp, t):
                        print("FAIL Cor2.11", fn, t); fails += 1
                        break
        # Result 2.5, (2.4), Corollary 2.12 on coordinate quotients
        for desc, H, pi in quotient_maps(G):
            if H.v == G.v:
                continue
            stats["quot"] += 1
            cc = G.v // H.v
            a = contract(H, pi, D)
            ca = autocorr(H, a)
            ok = ca[0] == n + lam * cc and (H.v == 1 or np.all(ca[1:] == lam * cc))
            ok = ok and a.sum() == s and np.all(np.abs(a) <= cc)
            sa = int(np.abs(a).sum())
            ok = ok and sa <= k and (k - sa) % 2 == 0
            for sign in (1, -1):
                Y = cc * np.ones(H.v, dtype=np.int64) - sign * a
                cy = autocorr(H, Y)
                mu = v - 2 * sign * s + lam
                ok = ok and cy[0] == n + cc * mu and (H.v == 1 or np.all(cy[1:] == cc * mu))
            if not ok:
                print("FAIL Res2.5/(2.4)", fn, desc); fails += 1
            if n != 0 and math.gcd(H.v, n) == 1 and H.v > 1:
                stats["cor212"] += 1
                ap = centroid_translate(H, a)
                if ap is None:
                    print("FAIL Cor2.12 no centroid", fn, desc); fails += 1
                else:
                    for t in mset(n, H.exp, H.v):
                        if not fixed_by(H, ap, t):
                            print("FAIL Cor2.12", fn, desc, t); fails += 1
                            break
    print(f"sets checked: {count}; failures: {fails}; applicable: {stats}")


if __name__ == "__main__":
    main()
