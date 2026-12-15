"""Brief 5 control: complete solution lists, Lat5 (no symmetry cut, no solution cap) against brute force over every
cell vector in the box. Usage: python bf5.py <out.tsv> <procs> <orbit|full> [limit]
orbit: instances of any status with small r (prime powers, even n and |U| > 1 included).
full: every (k, lam) with integral s on every abelian group of order <= 13 (D itself, no multiplier)."""
import sys, os, csv, re, math, random, itertools, subprocess
import numpy as np
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen5
from run5 import instances, EXE
MAXPTS = 6_000_000

def brute(D):
    r, box, w = D['r'], D['box'], np.array(D['w'], dtype=np.int64)
    base = 2 * box + 1; total = base ** r
    sols = []
    step = 1 << 18
    pw = base ** np.arange(r, dtype=np.int64)
    for start in range(0, total, step):
        idx = np.arange(start, min(total, start + step), dtype=np.int64)
        V = (idx[:, None] // pw[None, :]) % base - box
        ok = (V @ w == D['s']) & ((V * V) @ w == D['Q'])
        for b in V[ok]:
            b = [int(x) for x in b]
            if gen5.check_exact(D, b): sols.append(tuple(b))
    return set(sols)

def one(args):
    tag, v, k, lam, f, mode = args
    try:
        D = gen5.build(v, k, lam, f, mode)
    except Exception as ex:
        return f"{tag}\t{mode}\t({v},{k},{lam}) {f}\tGENERROR {type(ex).__name__} {ex}"
    if D is None: return None
    if D == 'DEAD':
        # rebuild without relations to brute-force: a DEAD row must have no solutions
        return f"{tag}\t{mode}\t({v},{k},{lam}) {f}\tDEAD (not brute-forced here)"
    if (2 * D['box'] + 1) ** D['r'] > MAXPTS: return None
    path = os.path.join(HERE, "rel", f"bf_{tag}_{os.getpid()}.txt")
    gen5.write(path, D)
    p = subprocess.run([EXE, path, "2000", "1e12", "600", "0", "1000000000"], capture_output=True, text=True)
    os.remove(path)
    res = [l for l in p.stdout.splitlines() if l.startswith("RESULT")]
    mine = {tuple(int(x) for x in l.split()[1:]) for l in p.stdout.splitlines() if l.startswith("SOL")}
    st = res[0].split()[1] if res else 'NORESULT'
    bf = brute(D)
    verdict = 'EQUAL' if (mine == bf and st in ('status=NONE', 'status=FOUND')) else 'DIFFER'
    return (f"{tag}\t{mode}\t({v},{k},{lam}) {f}\t{verdict}\tr={D['r']} box={D['box']} n={D['n']} primes={D['used']} items={len(D['items'])} "
            f"branch={D['nbranch']} engine={st} sols_engine={len(mine)} sols_brute={len(bf)}")

def abelian_groups(v):
    def parts(n, mx):
        if n == 1: yield []; return
        for d in range(2, min(n, mx) + 1):
            if n % d == 0:
                for rest in parts(n // d, d):
                    if not rest or rest[0] % d == 0 or True: yield [d] + rest
    seen = set()
    for p in parts(v, v):
        # invariant-factor form only: each factor divides the previous
        if all(p[i] % p[i + 1] == 0 for i in range(len(p) - 1)):
            t = tuple(sorted(p))
            if t not in seen: seen.add(t); yield list(t)

if __name__ == "__main__":
    out, procs, kind = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 400
    tasks = []
    if kind == 'orbit':
        inst = instances(); random.seed(55)
        ids = [i for i, x in inst.items() if x['v'] <= 200]
        random.shuffle(ids)
        for i in ids[:limit]:
            x = inst[i]; tasks.append((i, x['v'], x['k'], x['lam'], x['f'], 'orbit'))
    else:
        for v in range(4, 14):
            for f in abelian_groups(v):
                for k in range(2, v + 1):
                    for lam in range(-k, k):
                        n = k - lam
                        if n < 2: continue
                        t = n + lam * v
                        if t <= 0 or math.isqrt(t) ** 2 != t: continue
                        if (k * (k - 1) - lam * (v - 1)) % 2: continue
                        tasks.append((f"v{v}k{k}l{lam}g{'x'.join(map(str, f))}", v, k, lam, f, 'full'))
    with Pool(procs) as pool, open(out, 'a', encoding='utf-8') as fo:
        for line in pool.imap_unordered(one, tasks):
            if line: fo.write(line + '\n'); fo.flush()
