"""Independent test of Theorem 1 / 1' (scratch/mcfarland-m/proof.md) on ALL integer elements a of Z[G] with
coefficients in [-R, R], a(0) > 0 (translate/sign normalisation), on small abelian groups.
M-condition written from Miller arXiv:2511.10231 (7)-recursion, not from mcf.py."""
import itertools, math, sys
import numpy as np

TABLE = {1: set(), 2: {2, 7}, 3: {2, 3, 11, 13}, 4: {2, 3, 7, 31}}

def pf(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def m_ok(m, vq):
    """exists a recursion choice with gcd(v, M(m)) = 1; vq = set of primes of v."""
    if m <= 4:
        return not (TABLE[m] & vq)
    f = pf(m)
    if set(f) & vq: return False
    u = (m * m - m) // 2
    for p, e in f.items():
        if all(pow(p, j, q) != 1 for q in vq for j in range(1, u + 1)) and m_ok((m // p ** e) ** 2, vq):
            return True
    return False

def selfconj(p, e):
    return any(pow(p, j, e) == (e - 1) % e for j in range(0, 2 * e + 1))

def ispow(t, p, e):
    return any(pow(p, f, e) == t % e for f in range(0, 2 * e + 1))

def groups(vmin, vmax):
    out = []
    def rec(pre, rest):
        if rest == 1:
            out.append(tuple(pre)); return
        for d in range(2, rest + 1):
            if rest % d == 0 and (not pre or pre[-1] % d == 0):
                rec(pre + [d], rest // d)
    for v in range(vmin, vmax + 1): rec([], v)
    return [tuple(reversed(g)) for g in out]  # invariant factors, each divides the next

def run(ms, R, chunk=400000):
    v = math.prod(ms); e = math.lcm(*ms); vq = set(pf(v))
    els = list(itertools.product(*[range(x) for x in ms]))
    ix = {x: i for i, x in enumerate(els)}
    sub = np.array([[ix[tuple((a - b) % q for a, b, q in zip(x, g, ms))] for x in els] for g in els])  # sub[g][x] = x-g
    mul = {t: np.array([ix[tuple(t * a % q for a, q in zip(x, ms))] for x in els]) for t in range(1, e) if math.gcd(t, e) == 1}
    base = 2 * R + 1
    total = base ** (v - 1) * R
    stats = dict(sols=0, tests1=0, tests1p=0, nontriv1=0, fail=0)
    fails = []
    for start in range(0, total, chunk):
        idx = np.arange(start, min(total, start + chunk), dtype=np.int64)
        A = np.zeros((len(idx), v), dtype=np.int16)
        A[:, 0] = idx % R + 1; r = idx // R
        for j in range(1, v):
            A[:, j] = r % base - R; r //= base
        AC = np.stack([(A * A[:, sub[g]]).sum(1) for g in range(v)], 1)
        mu = AC[:, 1]
        good = np.all(AC[:, 1:] == mu[:, None], 1) & (AC[:, 0] - mu >= 1)
        for a in A[good]:
            a = a.astype(np.int64)
            ac0 = int((a * a).sum()); mu_ = int((a * a[sub[1]]).sum()); n = ac0 - mu_
            stats['sols'] += 1
            f = pf(n)
            for t, pt in mul.items():
                if t == 1: continue
                at = np.zeros(v, dtype=np.int64); at[pt] = a          # a^(t)(t x) = a(x)
                isplus = any(np.array_equal(at, a[sub[g]]) for g in range(v))  # a^(t)(x) = a(x - g)
                for prime_mode in ('T1', 'T1p'):
                    goodp = [p for p in f if v % p and (ispow(t, p, e) or (prime_mode == 'T1p' and selfconj(p, e)))]
                    adm = False
                    for ex in itertools.product(*[range(f[p] + 1) for p in goodp]):
                        n1 = math.prod(p ** x for p, x in zip(goodp, ex))
                        if m_ok(n // n1, vq): adm = True; break
                    if not adm: continue
                    stats['tests1' if prime_mode == 'T1' else 'tests1p'] += 1
                    if not isplus:
                        stats['fail'] += 1; fails.append((ms, prime_mode, t, n, mu_, a.tolist()))
    return stats, fails

if __name__ == "__main__":
    R, vmin, vmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for ms in groups(vmin, vmax):
        st, fl = run(ms, R)
        print(ms, "R", R, st, flush=True)
        for x in fl[:5]: print("  FAIL", x, flush=True)
