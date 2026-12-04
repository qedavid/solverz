"""Independent exhaustive check under C9 (Lean: IsSDS.exists_translate_fixed'): if gcd(v, n) = 1, some translate of
an SDS is fixed by every t prime to v with t = p^f mod exp(G) for each prime p | n. So it suffices to search
M-invariant ternary functions. DFS over M-orbits (0/+/-), weight and sign-sum pruning, exact autocorrelation at
the end. Returns the number of SDS found (0 = the case is excluded) or None when over budget."""
import itertools, math, sys, time
import numpy as np
sys.path.insert(0, "."); from fac import factorint
def c9(ms, n):
    v, e = math.prod(ms), math.lcm(*ms)
    pows = [{pow(p, f, e) for f in range(e + 1)} for p in factorint(n)]
    return [t for t in range(1, e) if math.gcd(t, v) == 1 and all(t in P for P in pows)]
def search(ms, k, lam, budget=float(__import__('os').environ.get('BUDGET', '60'))):
    v = math.prod(ms); n = k - lam
    if math.gcd(v, n) != 1: return "C9 n/a"
    s2 = k + lam * (v - 1); s = math.isqrt(s2); assert s * s == s2
    M = c9(ms, n)
    elems = list(itertools.product(*[range(d) for d in ms])); idx = {x: i for i, x in enumerate(elems)}
    orb, seen = [], set()
    for x in elems:
        if x in seen: continue
        o = {tuple(t * a % d for a, d in zip(x, ms)) for t in M}; seen |= o; orb.append([idx[y] for y in o])
    orb.sort(key=len, reverse=True)
    sizes = [len(o) for o in orb]; suf = [sum(sizes[i:]) for i in range(len(sizes) + 1)]
    # translation table: shift[g][x] = index of x+g
    arr = np.array(elems); shifts = [np.array([idx[tuple((a + b) % d for a, b, d in zip(x, g, ms))] for x in elems]) for g in elems[1:]]
    t0 = time.time(); found = 0; D = np.zeros(v, dtype=np.int64)
    def rec(i, w, sm):
        nonlocal found
        if time.time() - t0 > budget: raise TimeoutError
        if w == k:
            if abs(sm) != s: return
            if all(int(D @ D[sh]) == lam for sh in shifts): found += 1
            return
        if i == len(orb) or w + suf[i] < k: return
        if min(abs(sm - s), abs(sm + s)) > k - w: return
        o, z = orb[i], sizes[i]
        rec(i + 1, w, sm)
        if w + z <= k:
            for sg in ((1,) if w == 0 else (1, -1)):
                D[o] = sg; rec(i + 1, w + z, sm + sg * z); D[o] = 0
    try: rec(0, 0, 0)
    except TimeoutError: return None
    return found, len(orb), len(M)
if __name__ == "__main__":
    for arg in sys.argv[1:]:
        ms = [int(x) for x in arg.split(":")[0].split(",")]; k = int(arg.split(":")[1])
        print(arg, search(ms, k, 0), flush=True)
