"""All 64 octic cyclotomic numbers computed directly (own code) vs the target's forms.npy, for primes p = 1 mod 8.
Classes by x^f (chunked numpy pow), cyclotomic numbers by bincount; X, Y, A, B from S(2,2), S(1,3) (notes'
definitions). Also records sub-class labels (ind 2 mod 8, Y mod 8, B mod 8, X mod 16, A mod 16) to show the
4-case split needs no refinement.
Usage: python cycbig.py small PMAX | python cycbig.py big LO HI COUNT SEED"""
import sys, os, ctypes, math, random, collections
import numpy as np
if os.name == "nt":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
forms = np.load("../signed-lehmer/forms.npy")   # [case, i, j, (q, X, Y, A, B, 1)]
CH = 1 << 22

def isprime(n):
    if n < 2: return False
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % a == 0: return n == a
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):          # deterministic below 3.4e14
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def primroot(p):
    m, fs, d = p - 1, [], 2
    while d * d <= m:
        if m % d == 0:
            fs.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: fs.append(m)
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))

def powmod_arr(x, e, p):
    r = np.ones_like(x); b = x.copy()
    while e:
        if e & 1: r = r * b % p
        b = b * b % p; e >>= 1
    return r

def cyc(p):
    g = primroot(p); f = (p - 1) // 8; z = pow(g, f, p)
    zk = np.array([pow(z, k, p) for k in range(8)], dtype=np.int64)
    order = np.argsort(zk); zs = zk[order]
    cls = np.empty(p, dtype=np.int8); cls[0] = 8
    for s in range(1, p, CH):
        x = np.arange(s, min(s + CH, p), dtype=np.int64)
        v = powmod_arr(x, f, p)
        pos = np.searchsorted(zs, v)
        assert np.all(zs[pos] == v)
        cls[s:s + len(x)] = order[pos]
    C = np.zeros(64, dtype=np.int64)
    for s in range(1, p - 1, CH):
        e = min(s + CH, p - 1)
        C += np.bincount(8 * cls[s:e].astype(np.int64) + cls[s + 1:e + 1], minlength=72)[:64]
    C = C.reshape(8, 8)
    ind2 = int(cls[2])
    return C, ind2, f

def S(c, a, b):
    v = [0, 0, 0, 0]
    for i in range(8):
        for j in range(8):
            e = (a * i + b * j) % 8
            v[e % 4] += int(c[i, j]) * (1 if e < 4 else -1)
    return v

def check(p):
    C, ind2, f = cyc(p)
    s = S(C, 2, 2); t = S(C, 1, 3)
    assert s[1] == 0 and s[3] == 0 and t[2] == 0 and t[1] == t[3]
    X, Y, A, B = s[0], s[2] // 2, t[0], t[1]
    assert X * X + 4 * Y * Y == p == A * A + 2 * B * B
    case = 2 * (f % 2) + (ind2 % 4 == 2)
    vec = np.array([p, X, Y, A, B, 1], dtype=object)
    pred = np.array([[int(np.dot(forms[case, i, j].astype(object), vec)) for j in range(8)] for i in range(8)])
    ok = np.array_equal(pred, 64 * C.astype(object))
    lab = (case, ind2 % 8, Y % 8, B % 8, X % 16, A % 16)
    return ok, lab

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "small":
        ps = [p for p in range(17, int(sys.argv[2]), 8) if isprime(p)]
    else:
        lo, hi, cnt, seed = map(int, sys.argv[2:6]); rng = random.Random(seed); ps = set()
        while len(ps) < cnt:
            p = rng.randrange(lo, hi) // 16 * 16 + 9           # p = 9 mod 16 (f odd)
            if isprime(p): ps.add(p)
        ps = sorted(ps)
    bad, labs = [], collections.Counter()
    for k, p in enumerate(ps):
        ok, lab = check(p)
        labs[lab] += 1
        if not ok: bad.append(p)
        if mode == "big": print(p, "case", lab[0], "ind2 mod 8", lab[1], "OK" if ok else "MISMATCH", flush=True)
    print(mode, "primes", len(ps), "range", ps[0], ps[-1], "mismatches", len(bad), bad[:10])
    for c in range(4):
        sub = {k: v for k, v in labs.items() if k[0] == c}
        for idx, name in [(1, "ind2 mod 8"), (2, "Y mod 8"), (3, "B mod 8"), (4, "X mod 16"), (5, "A mod 16")]:
            cnts = collections.Counter()
            for k, v in sub.items(): cnts[k[idx]] += v
            print(f"  case {c} {name}: {dict(sorted(cnts.items()))}")
        joint = collections.Counter()
        for k, v in sub.items(): joint[k[1:]] += v
        print(f"  case {c}: joint sub-classes (ind2 mod 8, Y, B mod 8, X, A mod 16) hit: {len(joint)}, min count {min(joint.values()) if joint else 0}")
