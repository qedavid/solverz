"""Independent helpers (refuter): rows from instances.csv, Tan's group read literally from C77's `hq`."""
import csv, math, re, itertools
INST = "../../../instances.csv"

def rows():
    out = {}
    for r in csv.DictReader(open(INST, encoding="utf-8")):
        m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"])
        if m:
            out[r["id"]] = dict(id=r["id"], v=int(m[1]), k=int(m[2]), lam=int(m[3]),
                                ds=[int(x) for x in m[4].split(",")], status=r["status"])
    return out

def primes(x):
    return [q for q in range(2, x + 1) if x % q == 0 and all(q % d for d in range(2, int(q ** .5) + 1))]

def tan_units(p, r, n):
    """All T mod p r, units, r T = r (mod p r), and for every prime q | n some a, e with
    q^a | p r and T = q^e (mod p r / q^a): literally IsSDS.exists_channel_shift's hT, hq."""
    m = p * r
    out = []
    for T in range(m):
        if math.gcd(T, m) != 1 or (r * T) % m != r % m:
            continue
        ok = True
        for q in primes(n):
            good = False
            a = 0
            while m % (q ** a) == 0:
                mod = m // q ** a
                if any(T % mod == pow(q, e, mod) for e in range(2 * m)):
                    good = True
                    break
                a += 1
            if not good:
                ok = False
                break
        if ok:
            out.append(T)
    return out

def mult_res(r, n):
    """C10's hypothesis on H = ZMod r: t coprime to r, for each prime q | n some f with t = q^f (mod r)."""
    return [t for t in range(1, r) if all(any(t == pow(q, f, r) for f in range(r)) for q in primes(n))]

def selfconj(p, r):
    return any(pow(p, f, r) == r - 1 for f in range(1, r))
