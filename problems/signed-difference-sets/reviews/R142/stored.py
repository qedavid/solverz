"""R142: the statements of Section 8 tested on the stored sets (objects/), and the counterexample to Theorem 8.4 as printed."""
import itertools, math
import numpy as np
from common import load, is_sds, all_objects


def primes(n):
    out, d = [], 2
    n = abs(n)
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def self_conj(q, e):
    while e % q == 0:
        e //= q
    if e == 1:
        return True
    x = 1
    for _ in range(e):
        x = x * q % e
        if x == e - 1:
            return True
    return False


def in_decomp(t, q, e):
    while e % q == 0:
        e //= q
    x = 1 % e
    for _ in range(e + 1):
        if (t - x) % e == 0:
            return True
        x = x * q % e
    return False


objs = []
for o in all_objects():
    dims, v, k, lam, D = load(o)
    objs.append((o, dims, v, k, lam, D))
print("stored sets:", len(objs), "all SDS:", all(is_sds(D, k, lam) for (_, _, _, k, lam, D) in objs if D.size <= 5000))

# ---------------------------------------------------------------- Theorem 8.4
print("\n== Theorem 8.4 on the stored sets with n = q^2, q odd prime, Sylow q-subgroup Z_q^2 ==")


def line_blocks(o, dims, v, k, lam, D, q, verbose=True):
    """K = elements of order dividing q. Returns the data of the theorem or the first failure."""
    els = list(itertools.product(*[range(m) for m in dims]))
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, dims))
    mul = lambda t, x: tuple((t * a) % m for a, m in zip(x, dims))
    zero = tuple(0 for _ in dims)
    K = [x for x in els if mul(q, x) == zero]
    assert len(K) == q * q
    lines = []
    seen = set()
    for x in K:
        if x == zero or x in seen:
            continue
        L = [mul(t, x) for t in range(q)]
        seen.update(L)
        lines.append(L)
    assert len(lines) == q + 1
    # cosets of K
    rep = {}
    cosets = []
    for x in els:
        if x in rep:
            continue
        C = [add(x, z) for z in K]
        for y in C:
            rep[y] = len(cosets)
        cosets.append(C)
    sums = [sum(int(D[y]) for y in C) for C in cosets]
    res = {"sums": sums}
    if any(sv % q for sv in sums):
        res["fail"] = "a coset sum is not divisible by q"
        return res
    Delta = [sv // q for sv in sums]
    vals = sorted(set(Delta))
    cnt = {x: Delta.count(x) for x in vals}
    ok_shape = False
    Vn = len(cosets)
    for b in vals + [x - 1 for x in vals] + [x + 1 for x in vals]:
        for eps in (1, -1):
            if sorted(Delta) == sorted([b] * (Vn - 1) + [b + eps]):
                ok_shape = True
                bb, ee = b, eps
    res["Delta"] = cnt
    if not ok_shape:
        res["fail"] = "Delta is not b + eps*delta"
        return res
    res["k_formula"] = (q * q + Vn * bb * bb + 2 * ee * bb, k)
    # owners
    alpha = [0] * Vn
    beta = [0] * Vn
    for L in lines:
        owners = 0
        for ci, C in enumerate(cosets):
            done = set()
            ls = []
            for x in C:
                if x in done:
                    continue
                cos = [add(x, z) for z in L]
                done.update(cos)
                ls.append(sum(int(D[y]) for y in cos))
            d = Delta[ci]
            if all(x == d for x in ls):
                continue
            for eta in (1, -1):
                if sorted(ls) == sorted([d + eta] * (q - 1) + [d + eta * (1 - q)]):
                    owners += 1
                    if eta == 1:
                        alpha[ci] += 1
                    else:
                        beta[ci] += 1
                    break
            else:
                res["fail"] = f"line sums {ls} in a coset with Delta {d}"
                return res
        if owners != 1:
            res["fail"] = f"a line with {owners} owners"
            return res
    ky = [sum(abs(int(D[y])) for y in C) for C in cosets]
    res["conds"] = all((Delta[i] + alpha[i] - beta[i]) % q == 0 and ky[i] == Delta[i] ** 2 + (q - 1) * (alpha[i] + beta[i]) for i in range(Vn))
    res["sum_ab"] = sum(alpha) + sum(beta)
    return res


for (o, dims, v, k, lam, D) in objs:
    n = k - lam
    r = math.isqrt(n) if n > 0 else 0
    if r * r != n or r < 3 or primes(r) != [r] or v > 3000:
        continue
    q = r
    qparts = sorted(m for m in ([q ** next(e for e in range(20) if (mm // q ** e) % q) for mm in dims]) if m > 1)
    if qparts != [q, q]:
        continue
    Vexp = 1
    Vord = 1
    for m in dims:
        while m % q == 0:
            m //= q
        Vexp = math.lcm(Vexp, m)
        Vord *= m
    sc = self_conj(q, Vexp)
    res = line_blocks(o, dims, v, k, lam, D, q)
    print(o, dims, (v, k, lam), f"q={q} |V|={Vord} self-conj mod exp V={Vexp}: {sc}", {a: b for a, b in res.items() if a != "sums"})

print("\n== Theorem 8.4 as printed, q | |V|: G = Z_3^3, V = Z_3, rho = one coordinate (K = its kernel = Z_3^2) ==")
for (o, dims, v, k, lam, D) in objs:
    if dims == (3, 3, 3) and k - lam == 9:
        out = []
        for ax in range(3):
            sums = [int(np.take(D, y, axis=ax).sum()) for y in range(3)]
            out.append(sums)
        print(o, (v, k, lam), "SDS:", is_sds(D, k, lam), "sums of D over rho^-1(y), rho = coordinate 1,2,3:", out,
              " all divisible by 3:", all(x % 3 == 0 for s_ in out for x in s_))

# ---------------------------------------------------------------- Theorem 8.2
print("\n== Theorem 8.2 on the stored sets with n = p^2 and a quotient Z_p^2: the two conditions never hold together; Y_L = q+1 mod p ==")
for (o, dims, v, k, lam, D) in objs:
    n = k - lam
    r = math.isqrt(n) if n > 0 else 0
    if r * r != n or r < 2 or primes(r) != [r]:
        continue
    p = r
    idx = [i for i, m in enumerate(dims) if m % p == 0]
    if len(idx) < 2:
        continue
    c = v // (p * p)
    q2 = 1 + lam * c
    q = math.isqrt(q2)
    assert q * q == q2
    s = int(D.sum())
    sign = 1 if s >= 0 else -1
    cond = (c * p < q + p - 1) and ((q + 1) % p != 0)
    # one quotient Z_p^2: the first two coordinates divisible by p, reduced mod p
    i, j = idx[0], idx[1]
    a = np.zeros((p, p), dtype=np.int64)
    for x in itertools.product(*[range(m) for m in dims]):
        if D[x]:
            a[x[i] % p, x[j] % p] += sign * int(D[x])
    res = set()
    for d in [(1, m) for m in range(p)] + [(0, 1)]:
        for g in itertools.product(range(p), repeat=2):
            res.add(sum(int(a[(g[0] + t * d[0]) % p, (g[1] + t * d[1]) % p]) for t in range(p)) % p)
    if v <= 400 or cond:
        print(o, dims, (v, k, lam), f"p={p} c={c} q={q}: cp<q+p-1 and p not | q+1: {cond}; residues of Y_L mod p: {sorted(res)}; (q+1) mod p = {(q+1) % p}, (q-1) mod p = {(q-1) % p}")

# ---------------------------------------------------------------- Corollary 8.8
print("\n== Corollary 8.8 on the stored cyclic sets (v <= 400): every u | v, p | u, T in the decomposition groups ==")
tested = 0
fails = 0
second = 0
for (o, dims, v, k, lam, D) in objs:
    if len(dims) != 1 or v > 400:
        continue
    n = k - lam
    if n <= 0:
        continue
    pn = primes(n)
    for u in [d for d in range(2, v + 1) if v % d == 0]:
        a = [0] * u
        for x in range(v):
            a[x % u] += int(D[x])
        for p in primes(u):
            w = u // p
            while w % p == 0:
                w //= p
            # the statement allows any w with u = p^(b+1) w; the weakest hypothesis is gcd(n, p-free part) = 1
            if math.gcd(n, w) != 1:
                continue
            for T in range(1, u):
                if math.gcd(T, u) != 1 or not all(in_decomp(T, q, u) for q in pn):
                    continue
                tested += 1
                found = []
                for eps in (1, -1):
                    for x0 in range(u):
                        C = [a[(T * x) % u] - eps * a[(x - x0) % u] for x in range(u)]
                        if all(C[(x + u // p) % u] == C[x] for x in range(u)):
                            found.append((eps, x0))
                if not found:
                    fails += 1
                    print("  FAIL", o, v, u, p, T)
                r = u // p
                if r != p and primes(r) == [r] and n % r and T % p == 1:
                    second += 1
                    if not any(eps == 1 and (r * x0) % u == 0 for eps, x0 in found):
                        fails += 1
                        print("  FAIL (second statement)", o, v, u, p, T, found)
print("triples (set, quotient, p, T) tested:", tested, "; of them for the second statement:", second, "; failures:", fails)

# ---------------------------------------------------------------- Theorem 8.9
print("\n== Theorem 8.9 on the stored cyclic sets with v = p w, p not | w, n = p^e, n/p = 3 mod 4 ==")


def hyp89(p, w):
    for d in range(1, w):
        if ((p - 1) * d) % w:
            continue
        if not any((4 * x) % w == 0 and (x * d) % w != 0 and (2 * x * d) % w == 0 for x in range(w)):
            return False
    return True


def shape89(D, v, p, w, lam, n):
    """Is some translate of D of the form P A + X0 (constant on (l, y), l != 0, for each y)?"""
    for g in range(v):
        ok = True
        A = {}
        X0 = {}
        for y in range(w):
            # elements with residue y mod w: x = y' such that x = y mod w; l = x mod p
            vals = {}
            for x in range(v):
                if x % w == y:
                    vals[x % p] = int(D[(x - g) % v])
            others = {vals[l] for l in range(1, p)}
            if len(others) != 1:
                ok = False
                break
            A[y] = others.pop()
            X0[y] = vals[0] - A[y]
        if ok:
            auto = all(sum(X0[y] * X0[(y + h) % w] for y in range(w)) == (n if h == 0 else 0) for h in range(w))
            cnt = sum(A[y] * (p * A[y] + 2 * X0[y]) for y in range(w))
            return True, auto, cnt == lam, max(abs(x) for x in X0.values()), sum(1 for y in A if A[y])
    return (False,)


for (o, dims, v, k, lam, D) in objs:
    if len(dims) != 1:
        continue
    n = k - lam
    if n <= 0:
        continue
    pn = primes(n)
    if len(pn) != 1:
        continue
    p = pn[0]
    if v % p or (v // p) % p or (n // p) % 4 != 3:
        continue
    w = v // p
    h = hyp89(p, w)
    print(o, (v, k, lam), f"p={p} w={w} n={n}: hypothesis on Z_w: {h}; translate of the form PA+X0, X0X0^(-1)=n, count=lam, max|X0|, #A!=0:", shape89(D, v, p, w, lam, n),
          f"; lam >= 2n-2w: {lam >= 2 * n - 2 * w}" if p >= 10 else "")
print("hypothesis of Theorem 8.9 for small (p, w):",
      {(p, w): hyp89(p, w) for p in (3, 7, 11) for w in (1, 2, 4, 5, 8, 10, 12, 13, 20) if w % p})
