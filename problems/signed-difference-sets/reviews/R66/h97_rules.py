"""Independent W2 / PZ rule check (H97 refuter). Pure Python, exact integers."""
import math, re, csv
from functools import reduce

WT = r"problems/signed-difference-sets"
KEY = re.compile(r"SDS\((-?\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")


def factor(n):
    n, out, d = abs(n), {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def exp_of(shape):
    return reduce(lambda a, b: a * b // math.gcd(a, b), shape, 1)


def power_witness(q, t, e):
    """least f >= 0 with q^f = t mod e, else None (search the full cycle)."""
    x = 1 % e
    for f in range(e + 1):
        if x == t % e:
            return f
        x = x * q % e
    return None


def w2_hyp(v, n, shape):
    """returns (ok, reason/witnesses)"""
    if math.prod(shape) != v:
        return False, "shape/v mismatch"
    if v % 2 == 0:
        return False, "v even"
    if n <= 0:
        return False, "n <= 0"
    if n % 4 != 2:
        return False, f"n mod 4 = {n % 4}"
    if math.gcd(v, n) != 1:
        return False, "gcd(v,n) > 1"
    e = exp_of(shape)
    wit = {}
    for q in factor(n):
        f = power_witness(q, 2, e)
        if f is None:
            return False, f"2 not in <{q} mod {e}>"
        wit[q] = f
    return True, f"exp {e}; 2 = q^f mod exp: {wit}"


def w2_kill(v, k, lam, shape):
    ok, why = w2_hyp(v, k - lam, shape)
    return ok and k not in ((v - 1) // 2, (v + 1) // 2), why


def pz_planar(v, k, lam):
    d = v - k
    return v % 2 == 1 and lam % 2 == 0 and d * (d - 1) == v - 1


def pz_kill(v, k, lam, shape):
    if not pz_planar(v, k, lam):
        return False, "not PZ"
    d = v - k
    kill, why = w2_kill(v, d, 1, shape)
    return kill, f"Z is ({v},{d},1), n_Z = {d-1}: {why}"


def rows():
    with open(WT + "/instances.csv", encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            m = KEY.fullmatch(r["key"])
            v, k, lam = int(m[1]), int(m[2]), int(m[3])
            shape = tuple(int(x) for x in m[4].split(","))
            yield r["id"], v, k, lam, shape, r["status"], r
