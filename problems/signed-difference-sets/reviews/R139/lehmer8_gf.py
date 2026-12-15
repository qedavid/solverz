"""Last sentence of Section 9: signed unions of the cyclotomic classes of order 8 in GF(q), q = 1 mod 8 a
prime power that is not prime, q <= bound. Brute force over all 3^9 sign patterns. Usage: python lehmer8_gf.py <bound>"""
import sys, itertools, random
import numpy as np

BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
random.seed(139)
EPS = np.array(list(itertools.product((-1, 0, 1), repeat=8)), dtype=np.int64)

def powers_of_x(p, k, f):
    """The sequence x^0, x^1, ... in F_p[x]/(x^k + f), as integers base p, until it returns to 1 (cap q-1)."""
    q = p ** k
    seq = []
    cur = [1] + [0] * (k - 1)
    for e in range(q - 1):
        code = 0
        for c in reversed(cur): code = code * p + c
        if e > 0 and code == 1: return seq
        seq.append(code)
        top = cur[-1]
        cur = [0] + cur[:-1]
        if top:
            for i in range(k): cur[i] = (cur[i] - top * f[i]) % p
    # one more step to confirm x^(q-1) = 1
    code = 0
    for c in reversed(cur): code = code * p + c
    return seq if code == 1 else []

def field(p, k):
    q = p ** k
    while True:
        f = [random.randrange(p) for _ in range(k)]
        if f[0] == 0: continue
        seq = powers_of_x(p, k, f)
        if len(seq) == q - 1 and len(set(seq)) == q - 1:
            return seq

def digits(codes, p, k):
    codes = np.asarray(codes); out = np.zeros((len(codes), k), dtype=np.int64)
    for i in range(k):
        out[:, i] = codes % p; codes = codes // p
    return out
def undigits(d, p):
    code = np.zeros(len(d), dtype=np.int64)
    for i in reversed(range(d.shape[1])): code = code * p + d[:, i]
    return code

def run(p, k):
    q = p ** k; f = (q - 1) // 8
    seq = np.array(field(p, k), dtype=np.int64)          # seq[e] = g^e
    cls = np.full(q, -1, dtype=np.int64); cls[seq] = np.arange(q - 1) % 8
    dg = digits(seq, p, k)
    T = np.zeros((8, 8, 8), dtype=np.int64)
    for m in range(8):
        z = undigits((dg + dg[m]) % p, p)
        ok = z != 0
        np.add.at(T[m], (cls[z[ok]], cls[seq[ok]]), 1)
    quad = np.stack([np.einsum('ni,ij,nj->n', EPS, T[m], EPS) for m in range(8)], axis=1)
    res = []
    for e0 in (-1, 0, 1):
        lam = quad + e0 * (EPS + np.roll(EPS, -(4 * f) % 8, axis=1))
        for n in np.nonzero((lam == lam[:, :1]).all(axis=1))[0]:
            eps = tuple(int(v) for v in EPS[n])
            res.append(((e0,) + eps, f * sum(1 for v in eps if v) + (1 if e0 else 0), int(lam[n, 0])))
    return res

def trivial(d):
    e0, eps = d[0], d[1:]
    if all(v == eps[0] for v in eps): return True            # 0, +-[0], +-G, +-(G-[0]), +-(G-2[0]) (and +-(G - [0]) variants)
    if e0 == 0 and all(eps[i] == -eps[(i + 1) % 8] for i in range(8)) and eps[0] != 0: return True   # Paley conference
    return False

def prime_powers(bound):
    out = []
    for p in range(3, int(bound ** 0.5) + 1, 2):
        if all(p % d for d in range(3, int(p ** 0.5) + 1, 2)):
            k = 2
            while p ** k <= bound:
                if p ** k % 8 == 1: out.append((p ** k, p, k))
                k += 1
    return sorted(out)

for q, p, k in prime_powers(BOUND):
    res = [r for r in run(p, k) if not trivial(r[0])]
    def small_orbit(d):
        return min((sg * d[0],) + tuple(sg * d[1 + (i - j) % 8] for i in range(8)) for sg in (1, -1) for j in range(8))
    reps = sorted({(small_orbit(d), kk, lam) if small_orbit(d) == d else (small_orbit(d), None, None) for d, kk, lam in res}, key=str)
    par = sorted({(kk, lam) for d, kk, lam in res})
    print(f"q={q}={p}^{k}: {len(res)} nontrivial sign patterns; parameters (k,lambda): {par}", flush=True)
