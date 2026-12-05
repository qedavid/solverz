"""A1 (Arasu-Ma 2001 Lemma 3.2 / Prop 2.1 in SDS form), independent check of the 9 claimed kills.
G = Z_p x H, p odd, p not | |H|, n = p^(2r) m, gcd(m, v) = 1. Twisted case: every delta != 0 in H with
o(delta) | gcd(p-1, w) must be separated by a character chi_H with p self-conjugate mod o(chi_H).
Untwisted: X0 in Z[H], entries 0,+-1,+-2, X0 X0^(-1) = n, fixed (after translation) by
M_H = cap_(q|n) <q> mod w; counts b + c + 4d = n, (p-2)c + (p-4)d + p e = lam, b+c+d+e <= |H|."""
import math, itertools, sys
import numpy as np
from common import factor, parse_key, Grp, mgroup, cyc, PROB
import csv

def selfconj(q, mq):
    return mq <= 2 or (mq - 1) in cyc(q, mq)

def order(G, i):
    x = G.elts[i]
    return math.lcm(*[d // math.gcd(a, d) for a, d in zip(x, G.inv)]) if x else 1

def analyse(key, ENUMCAP=3_000_000):
    v, k, lam, inv = parse_key(key)
    n = k - lam
    fn = factor(n)
    out = {}
    for p in fn:
        if p == 2 or v % p or (v // p) % p == 0:
            continue      # need Sylow p = Z_p
        if fn[p] % 2:
            continue
        m = n // p ** fn[p]
        if math.gcd(m, v) != 1:
            continue
        Hinv = [d // p if d % p == 0 else d for d in inv]
        Hinv = [d for d in Hinv if d > 1]
        H = Grp(Hinv)
        w = H.e
        # S1 hypothesis on the primes of m
        ok = all(len(cyc(pow(q, len(cyc(q, w)), p), p)) == p - 1 for q in factor(m)) if m > 1 else True
        if not ok:
            out[p] = "S1 fails"; continue
        # twisted case: for each delta, a separating character chi_h(x) = exp(2 pi i <h, x>)
        g = math.gcd(p - 1, w)
        alive_twists = []
        for i in range(1, H.v):
            if g % order(H, i):
                continue
            sep = False
            for j in range(1, H.v):
                pair = sum(a * b * (w // d) for a, b, d in zip(H.elts[i], H.elts[j], H.inv)) % w
                if pair == 0:
                    continue
                if selfconj(p, order(H, j)):
                    sep = True; break
            if not sep:
                alive_twists.append(H.elts[i])
        # untwisted counts
        hH = H.v
        r_ = math.isqrt(n)
        counts = [(n - c - 4 * d, c, d, (lam - (p - 2) * c - (p - 4) * d) // p)
                  for d in range(n // 4 + 1) for c in range(n - 4 * d + 1)
                  if (lam - (p - 2) * c - (p - 4) * d) >= 0 and (lam - (p - 2) * c - (p - 4) * d) % p == 0
                  and (n - 3 * d) + (lam - (p - 2) * c - (p - 4) * d) // p <= hH]
        res = dict(p=p, H=Hinv, twist_alive=alive_twists, n_square=(r_ * r_ == n), counts=len(counts))
        if r_ * r_ == n and counts:
            res["X0"] = enum_x0(H, n, lam, p, counts, ENUMCAP)
        out[p] = res
    return out

def enum_x0(H, n, lam, p, counts, CAP):
    MH = mgroup(list(factor(n)), H.e)
    orbs = H.orbits(MH)
    R = len(orbs)
    sizes = [len(o) for o in orbs]
    lab = [0] * H.v
    for i, o in enumerate(orbs):
        for x in o:
            lab[x] = i
    reps = [o[0] for o in orbs if 0 not in o]
    C = np.zeros((len(reps), R, R), dtype=np.int64)
    for r, gg in enumerate(reps):
        for x in range(H.v):
            C[r, lab[x], lab[H.add(x, gg)]] += 1
    # DFS over orbits with sum of squares budget; values 0, +-1, +-2
    sols = []; nodes = 0
    order_ = sorted(range(R), key=lambda i: -sizes[i])
    rem_cap = [0] * (R + 1)
    for idx in range(R - 1, -1, -1):
        rem_cap[idx] = rem_cap[idx + 1] + 4 * sizes[order_[idx]]
    vals = [0] * R
    def dfs(idx, sq):
        nonlocal nodes
        nodes += 1
        if nodes > CAP:
            raise RuntimeError("cap")
        if sq == n:
            V = np.array(vals)
            ac = np.einsum('i,rij,j->r', V, C, V)
            if np.all(ac == 0):
                sols.append(list(V))
            return
        if idx == R or sq + rem_cap[idx] < n:
            return
        o = order_[idx]
        for x in (0, 1, -1, 2, -2):
            if sq + sizes[o] * x * x <= n:
                vals[o] = x
                dfs(idx + 1, sq + sizes[o] * x * x)
        vals[o] = 0
    try:
        dfs(0, 0)
    except RuntimeError:
        return ("cap", nodes)
    # count compatibility per solution
    comp = 0
    for V in sols:
        d = sum(sizes[i] for i in range(R) if abs(V[i]) == 2)
        N1 = sum(sizes[i] for i in range(R) if abs(V[i]) == 1)
        if any(dd == d and b + c == N1 for b, c, dd, e in counts):
            comp += 1
    return dict(R=R, nodes=nodes, sols=len(sols), count_compatible=comp)

if __name__ == "__main__":
    ids = sys.argv[1:]
    for r in csv.DictReader(open(PROB / "instances.csv", encoding="utf-8", newline="")):
        if r["id"] in ids:
            print(r["id"], r["key"], r["status"], analyse(r["key"]), flush=True)
