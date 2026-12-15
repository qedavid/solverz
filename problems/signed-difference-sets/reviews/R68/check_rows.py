"""H100: per row, parameters from instances.csv (worktree), class membership (n square, every prime of n
self-conjugate mod each character order / mod exp G), and complement positivity (T-A7) recomputed by hand-code."""
import csv, re, math, sys
SRC = r"problems/signed-difference-sets/instances.csv"
ROWS = "N321 N331 N373 N470 N739 N758 N759 N760 N761 N762 N764 N765 N766 N3710 N3716 N3806 N16859 N17519 N17651 N17659".split()
def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    return out + ([n] if n > 1 else [])
def selfconj(p, w):
    """exists j: p^j = -1 mod w' (w' = p-free part of w); brute force over the multiplicative order."""
    while w % p == 0: w //= p
    if w <= 2: return True
    return any(pow(p, j, w) == w - 1 for j in range(1, w + 1))
def lcm(a, b): return a * b // math.gcd(a, b)
if __name__ == "__main__":
    tab = {x['id']: x for x in csv.DictReader(open(SRC, encoding='utf-8'))}
    for rid in ROWS:
        x = tab[rid]; m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key'])
        v, k, l = int(m[1]), int(m[2]), int(m[3]); g = [int(t) for t in m[4].split(',')]
        assert math.prod(g) == v and all(g[i + 1] % g[i] == 0 for i in range(len(g) - 1)), rid
        n = k - l; s2 = k + l * (v - 1); s = math.isqrt(s2); rn = math.isqrt(n)
        e = 1
        for t in g: e = lcm(e, t)
        divs = [d for d in range(2, e + 1) if e % d == 0]
        sq = rn * rn == n
        cls_exp = sq and all(selfconj(p, e) for p in primes(n))
        bad = [(p, d) for p in primes(n) for d in divs if not selfconj(p, d)]
        # T-A7: q(q-1) <= (v-1)*floor(mu/4), mu = v - 2s + l, q = (k-s)/2 ; and the 1+D side
        q = (k - s) // 2; mu = v - 2 * s + l; pp = (k + s) // 2; mu2 = v + 2 * s + l
        ta7 = q * (q - 1) > (v - 1) * (mu // 4) or pp * (pp - 1) > (v - 1) * (mu2 // 4)
        print(rid, x['key'], x['status'], f"n={n} s={s} s^2ok={s*s==s2} rn={rn if sq else '-'} exp={e}",
              f"class={cls_exp}", f"nonselfconj={bad[:4]}", f"q={q} zeros={v-k} mu={mu} TA7kill={ta7}")
