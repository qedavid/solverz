"""Own exact helpers for the H101 review (independent of transfer-a's code)."""
import csv, math, re
WT = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets'
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')

def rows():
    return list(csv.DictReader(open(WT + '/instances.csv', encoding='utf-8')))

def parse(key):
    m = KEY.fullmatch(key)
    return int(m[1]), int(m[2]), int(m[3]), tuple(int(x) for x in m[4].split(','))

def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

def selfconj(p, e):
    """brute force: some p^j = -1 mod w, w the p-free part of e (w in {1, 2}: true)"""
    w = e
    while w % p == 0: w //= p
    if w <= 2: return True
    x = 1
    for _ in range(2 * w):
        x = x * p % w
        if x == w - 1: return True
    return False

def lcm_all(a):
    e = 1
    for x in a: e = e * x // math.gcd(e, x)
    return e

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def sc_divisors(dims, m):
    """all e >= 2 dividing exp G with every prime of m self-conjugate mod e"""
    ps = primes(m)
    return [e for e in divisors(lcm_all(dims)) if e >= 2 and all(selfconj(p, e) for p in ps)]

def quot_size(dims, e):
    h = 1
    for a in dims: h *= math.gcd(a, e)
    return h

def counts_feasible(vals, h, S1, S2, want_witness=False):
    """exact: nonnegative integers n_w (w in vals) with sum n = h, sum w n = S1, sum w^2 n = S2.
    DP over values; layer[count] : sum -> bitset of sums of squares. Returns (bool, witness or None)."""
    vals = sorted(set(vals))
    if not vals: return (h == 0 and S1 == 0 and S2 == 0), None
    lo = vals[0]
    t = [w - lo for w in vals]
    T1 = S1 - h * lo; T2 = S2 - 2 * lo * S1 + h * lo * lo
    if T1 < 0 or T2 < 0: return False, None
    mask = (1 << (T2 + 1)) - 1
    layer = [dict() for _ in range(h + 1)]; layer[0][0] = 1
    hist = []
    for ti in t:
        sq = ti * ti
        for cnt in range(h):                         # increasing count: unbounded multiplicity
            src = layer[cnt]; dst = layer[cnt + 1]
            for s0, bs in list(src.items()):
                s1 = s0 + ti
                if s1 > T1: continue
                b = (bs << sq) & mask
                if b: dst[s1] = dst.get(s1, 0) | b
        if want_witness: hist.append([dict(L) for L in layer])
    ok = bool((layer[h].get(T1, 0) >> T2) & 1)
    if not ok or not want_witness: return ok, None
    res = {}; cnt, s, q = h, T1, T2
    for i in range(len(t) - 1, -1, -1):
        prev = hist[i - 1] if i > 0 else None
        ti = t[i]; r = 0
        def has(c, s_, q_):
            if prev is None: return c == 0 and s_ == 0 and q_ == 0
            return q_ >= 0 and bool((prev[c].get(s_, 0) >> q_) & 1)
        while not has(cnt, s, q):
            cnt -= 1; s -= ti; q -= ti * ti; r += 1
        if r: res[vals[i]] = r
    return ok, res
