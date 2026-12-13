"""Lane 4: check Theorem 9.6 (R - N for an affine RDS) on Bose's cyclic RDS, n = 2, 3, 4, 6.
Q = (n+1)^2 = p^e. GF(Q^2) = GF(p^(2e)); w primitive; R = {i : Tr_{GF(Q^2)/GF(Q)}(w^i) = 1} in Z_{Q^2-1},
forbidden subgroup = multiples of Q+1 (GF(Q)*). Project to Z_{n(Q+1)} (quotient by subgroup of order (Q-1)/n),
translate so that the missed coset is N = multiples of (Q+1), and test (R - N) as an SDS."""
import itertools

def polymulmod(a, b, mod, p):
    res = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i+j] = (res[i+j] + x*y) % p
    d = len(mod)-1  # mod monic, coefficients low->high
    for k in range(len(res)-1, d-1, -1):
        c = res[k]
        if c:
            for t in range(d+1):
                res[k-d+t] = (res[k-d+t] - c*mod[t]) % p
    res = res[:d] + [0]*max(0, d-len(res))
    return tuple(res[:d])

def find_field(p, m):
    # find monic poly of degree m such that x is primitive
    order = p**m - 1
    primes = [q for q in range(2, order+1) if order % q == 0 and all(q % r for r in range(2, int(q**0.5)+1))]
    for coeffs in itertools.product(range(p), repeat=m):
        if coeffs[0] == 0: continue
        mod = list(coeffs) + [1]
        one = tuple([1] + [0]*(m-1)); x = tuple([0, 1] + [0]*(m-2))
        # compute powers
        pw = [one]; cur = one; seen = {one}
        ok = True
        for i in range(1, order+1):
            cur = polymulmod(list(cur), list(x), mod, p)
            if i < order and cur == one: ok = False; break
            pw.append(cur)
        if ok and cur == one:
            return mod, pw[:order]
    raise ValueError

def check(n):
    Q = (n+1)**2
    p = next(q for q in range(2, Q+1) if Q % q == 0); e = 0; t = Q
    while t > 1: t //= p; e += 1
    m = 2*e
    mod, pw = find_field(p, m)
    index = {v: i for i, v in enumerate(pw)}
    order = Q*Q - 1
    def add(a, b): return tuple((x+y) % p for x, y in zip(a, b))
    R = []
    for i in range(order):
        y = pw[i]; z = pw[(i*Q) % order]  # Frobenius y^Q
        tr = add(y, z)
        if tr == tuple([1]+[0]*(m-1)):
            R.append(i)
    assert len(R) == Q, len(R)
    v = n*(Q+1)
    Rimg = sorted(i % v for i in R)
    assert len(set(Rimg)) == Q
    Ncos = set(range(0, v, Q+1))
    # find the missed coset of N (cosets: residues mod Q+1)
    hit = set(r % (Q+1) for r in Rimg)
    missed = [c for c in range(Q+1) if c not in hit]; assert len(missed) == 1
    sh = (-missed[0]) % (Q+1)
    D = [0]*v
    for r in Rimg: D[(r+sh) % v] += 1
    for x in Ncos: D[x] -= 1
    assert all(c in (-1, 0, 1) for c in D)
    k = sum(1 for c in D if c)
    auto = set(sum(D[x]*D[(x+g) % v] for x in range(v)) for g in range(1, v))
    print(f"n={n}: Q={Q}, v={v}, k={k}, autocorrelations off 0 = {auto}, expected ({n*((n+1)**2+1)}, {(n+1)**2+n}, {n})")

for n in (2, 3, 4, 6):
    check(n)
