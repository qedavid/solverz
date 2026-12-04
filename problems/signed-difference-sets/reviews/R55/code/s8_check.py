"""O4 independent check of S8 (structure round): G = Z_q^2 x V, q odd prime, gcd(q,|V|)=1, n = q^2,
q self-conjugate mod every divisor w >= 3 of exp V. Derivation (O4, by hand, see handoff): every fibre on a coset of
U = Z_q^2 is T + sum of signed lines of distinct slopes, each of the q+1 slopes in exactly one fibre; fibre sums q*tau with
tau = t on all fibres but one (t +- 1). Block types (O4's own enumeration of the cases):
  T = 0: r = 0 (empty), or r >= 1 concurrent lines, delta = sum of signs in {-1,0,1}, r = delta mod 2; support r(q-1)+|delta|
  T = +-1: m <= q lines of sign -T, no three concurrent; tau = T(q - m); support q^2 - m q + m(m-1)."""
import math, itertools, collections, sys
import rows

def factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def is_prime(q): return q >= 2 and all(q % d for d in range(2, math.isqrt(q) + 1))

def p_part_shape(shape, p):
    out = []
    for a in shape:
        e = 0
        while a % p == 0: a //= p; e += 1
        if e: out.append(p ** e)
    return sorted(out)

def selfconj_mod(q, w):
    # some power of q is -1 mod w
    if w <= 2: return True
    x = q % w; seen = set()
    while x not in seen:
        if x == w - 1: return True
        seen.add(x); x = x * q % w
    return False

def hyp(v, k, lam, shape):
    n = k - lam
    q = math.isqrt(n)
    if q * q != n or q < 3 or not is_prime(q): return None
    if p_part_shape(shape, q) != [q, q]: return None
    nV = v // (q * q)
    if nV == 1: return None
    expV = 1
    for a in shape:
        while a % q == 0: a //= q
        expV = math.lcm(expV, a)
    divs = [w for w in range(3, expV + 1) if expV % w == 0]
    if not all(selfconj_mod(q, w) for w in divs): return None
    return q, nV

def block_types(q):
    """(tau, r, support) for one fibre."""
    B = {(0, 0, 0)}
    for r in range(1, q + 2):
        for d in (-1, 0, 1):
            if (r - d) % 2 == 0: B.add((d, r, r * (q - 1) + abs(d)))
    for T in (1, -1):
        for m in range(0, q + 1):
            B.add((T * (q - m), m, q * q - m * q + m * (m - 1)))
    return B

def sizes(q, c):
    """set of (k, sum tau) reachable: c fibres, all tau = t but one t+-1, slopes total q+1."""
    B = block_types(q)
    bytau = collections.defaultdict(list)
    for tau, r, sup in B: bytau[tau].append((r, sup))
    out = set()
    for t in range(-q, q + 1):
        for d in (1, -1):
            if t + d not in bytau or t not in bytau: continue
            # DP over the c-1 ordinary fibres: states (slopes, support)
            st = {(0, 0)}
            for _ in range(c - 1):
                st = {(a + r, b + s) for a, b in st for r, s in bytau[t] if a + r <= q + 1}
            for r, s in bytau[t + d]:
                for a, b in st:
                    if a + r == q + 1: out.add((b + s, (c - 1) * t + t + d))
    return out

if __name__ == '__main__':
    inst = rows.instances(); res = rows.results(); t = rows.by_row(res)
    claimed = {rid for rid, (o, idea, r) in res['structure'].items() if o == 'none' and idea.startswith('S8')}
    cache = {}; tally = collections.Counter(); mine = set(); mine_s = set()
    for rid, I in inst.items():
        h = hyp(I['v'], I['k'], I['lam'], I['shape'])
        if not h: continue
        q, c = h
        if (q, c) not in cache: cache[(q, c)] = sizes(q, c)
        S = cache[(q, c)]
        ks = {kk for kk, _ in S}
        s = math.isqrt(I['k'] - I['lam'] + I['lam'] * I['v'])
        ok_k = I['k'] in ks
        ok_ks = any(kk == I['k'] and abs(q * st) == s for kk, st in S)
        others = {r: o for r, (o, _) in t[rid].items()}
        has_set = I['status'] == 'exists' or 'set' in others.values()
        tally[(I['status'], 'set elsewhere' if has_set and I['status'] != 'exists' else '', ok_k, ok_ks)] += 1
        if has_set and not ok_ks: print("CONTRADICTION", rid, I['key'], others)
        if I['status'] == 'open' and not has_set and not ok_k: mine.add(rid)
        if I['status'] == 'open' and not has_set and not ok_ks: mine_s.add(rid)
    for k_ in sorted(tally, key=str): print(k_, tally[k_])
    print("claimed", len(claimed), "mine(k only)", len(mine), "equal" if mine == claimed else ("diff", sorted(mine ^ claimed)))
    print("mine with the sum test too:", len(mine_s), "extra:", sorted(mine_s - mine))
    for rid in sorted(claimed, key=lambda x: int(x[1:])): print(rid, inst[rid]['key'], {r: o for r, (o, _) in t[rid].items()})
