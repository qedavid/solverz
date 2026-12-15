"""Refuter helpers (independent of the ideator's code): rows, objects, quotients, number theory."""
import csv, glob, itertools, math, os, re

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def table():
    out = []
    for r in csv.DictReader(open(os.path.join(ROOT, "instances.csv"), encoding="utf-8")):
        m = KEY.fullmatch(r["key"])
        out.append(dict(id=r["id"], status=r["status"], v=int(m[1]), k=int(m[2]), lam=int(m[3]),
                        ms=tuple(int(x) for x in m[4].split(",")), key=r["key"], lean=r["lean"]))
    return out


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def qfree(e, q):
    while e % q == 0:
        e //= q
    return e


def selfconj(q, e):
    """q^j = -1 mod (q-free part of e) for some j >= 0 (trivially true if that part is <= 2)."""
    w = qfree(e, q)
    if w <= 2:
        return True
    x = 1
    for _ in range(w):
        x = x * q % w
        if x == w - 1:
            return True
        if x == 1:
            return False
    return False


def in_cyclic_group(t, q, e):
    """t in <q> mod e (gcd(q, e) = 1)."""
    if e == 1:
        return True
    x = 1
    for _ in range(e + 1):
        if x % e == t % e:
            return True
        x = x * q % e
    return False


def inv_factors(ds):
    comps = {}
    for d in ds:
        for p, a in factor(d).items():
            comps.setdefault(p, []).append(p ** a)
    for p in comps:
        comps[p].sort(reverse=True)
    r = max((len(x) for x in comps.values()), default=0)
    return tuple(sorted(math.prod(x[i] for x in comps.values() if len(x) > i) for i in range(r)))


def coord_quotients(ms):
    """Every quotient type of prod Z_m as a coordinate quotient; yields (ds, invariant factors)."""
    seen = set()
    for ds in itertools.product(*[[d for d in range(1, x + 1) if x % d == 0] for x in ms]):
        inv = inv_factors(ds)
        if inv and inv not in seen:
            seen.add(inv)
            yield ds, inv


def load_object(path):
    L = open(path, encoding="utf-8").read().split("\n")
    head = L[0]
    ms = [int(x) for x in re.findall(r"C(\d+)", head.split("(")[0])]
    v, k, lam = [int(x) for x in re.search(r"\((\d+),\s*(\d+),\s*(-?\d+)\)", head).groups()]
    D = {}
    for ln in L[1:]:
        t = ln.split()
        if len(t) == len(ms) + 1 and t[-1] in "+-":
            D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
    return ms, v, k, lam, D


def objects():
    for p in sorted(glob.glob(os.path.join(ROOT, "objects", "O*.txt")), key=lambda s: int(re.search(r"O(\d+)", s)[1])):
        yield os.path.basename(p), load_object(p)


def contract(D, ds):
    F = {}
    for x, s in D.items():
        y = tuple(a % d for a, d in zip(x, ds))
        F[y] = F.get(y, 0) + s
    return F


def elements(ds):
    return list(itertools.product(*[range(d) for d in ds]))


def autocorr(F, ds):
    els = elements(ds)
    out = {}
    for g in els:
        out[g] = sum(F.get(x, 0) * F.get(tuple((a + b) % d for a, b, d in zip(x, g, ds)), 0) for x in els)
    return out


def isqrt_exact(S):
    if S < 0:
        return None
    r = math.isqrt(S)
    return r if r * r == S else None
