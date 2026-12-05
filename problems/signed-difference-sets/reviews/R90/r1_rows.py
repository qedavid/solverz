"""R1 independently: n = m^2; quotient H = U x V (U, V unions of prime-power components of a coordinate quotient),
gcd(m,|V|) = 1, |V| > Ncyc(U), every prime of m self-conjugate mod exp H  =>  s = +-m (mod |U||V|), |s -+ m| <= c|U||V|."""
import itertools, math
from collections import Counter
from ucom import *


def ncyc(us):
    """number of cyclic subgroups of prod Z_u."""
    e = math.lcm(*us) if us else 1
    tot = 0
    for d in range(1, e + 1):
        if e % d:
            continue
        # elements of order dividing d: prod gcd(d,u); order exactly d by Moebius
        cnt = 0
        for d2 in range(1, d + 1):
            if d % d2 == 0:
                mu = mobius(d // d2)
                if mu:
                    cnt += mu * math.prod(math.gcd(d2, u) for u in us)
        phi = sum(1 for x in range(1, d + 1) if math.gcd(x, d) == 1)
        tot += cnt // phi
    return tot


def mobius(n):
    f = factor(n)
    if any(a > 1 for a in f.values()):
        return 0
    return -1 if len(f) % 2 else 1


def r1(r):
    v, k, lam, ms = r["v"], r["k"], r["lam"], r["ms"]
    n = k - lam; m = isqrt_exact(n) if n > 0 else None; s = isqrt_exact(k + lam * (v - 1))
    if not m or m < 2 or s is None:
        return None
    pm = set(factor(m))
    inscope = False
    for ds, inv in coord_quotients(ms):
        h = math.prod(inv); c = v // h
        if not all(selfconj(q, inv[-1]) for q in pm):
            continue
        comps = [(p, p ** a) for d in inv for p, a in factor(d).items()]
        # U must contain all m-prime components; other components free
        forced = [x for x in comps if x[0] in pm]; free = [x for x in comps if x[0] not in pm]
        for asg in itertools.product((0, 1), repeat=len(free)):
            us = [x[1] for x in forced] + [free[j][1] for j in range(len(free)) if asg[j]]
            vs = [free[j][1] for j in range(len(free)) if not asg[j]]
            oU, oV = math.prod(us), math.prod(vs)
            if oV < 2 or oV <= ncyc(us):
                continue
            inscope = True
            M = oU * oV
            if not any((s - e * m) % M == 0 and abs(s - e * m) <= c * M for e in (1, -1)):
                return ("KILL", inv, us, vs)
    return ("scope",) if inscope else None


if __name__ == "__main__":
    cnt = Counter(); ex = []
    for r in table():
        x = r1(r)
        if x:
            cnt[(r["status"], x[0])] += 1
            if x[0] == "KILL" and r["status"] != "none":
                ex.append((r["id"], r["status"], r["key"], x))
    print(dict(cnt)); print(*ex[:20], sep="\n")
