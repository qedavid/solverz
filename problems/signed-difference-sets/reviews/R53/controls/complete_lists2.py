"""Control: my engine (ind.exe --nosym --all) against the complete SDS lists of small groups (validation/all_*.txt,
data from an exhaustive 3^v enumeration by another agent; used as data only). For every feasible (k, lam) with
gcd(v, n) > 1 and U, V nontrivial: expected count = 2 x (listed sets whose contraction on V is M-fixed)
(the lists hold one of D, -D). The M-fixed test and the U x V split here are my own code."""
import itertools, math, subprocess, sys, os
VAL = r"problems/signed-difference-sets/scratch/library/coverage/validation"
IND = sys.argv[1] if len(sys.argv) > 1 else r"problems/signed-difference-sets/scratch/parallel/3-join/ind/ind.exe"
MODE = sys.argv[2:]
GROUPS = {"6": [6], "10": [10], "12": [12], "14": [14], "15": [15], "18": [18], "20": [20], "21": [21], "22": [22],
          "2x6": [2, 6], "3x6": [3, 6], "2x10": [2, 10]}
def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def split(inv, n):
    P = [p for p in primes(math.prod(inv)) if n % p == 0]
    us = []
    for a in inv:
        r = 1
        for p in P:
            while (a // r) % p == 0: r *= p
        us.append(r)
    return us, [a // u for a, u in zip(inv, us)]
def mfixed(inv, n, word):
    us, ws = split(inv, n)
    vd = [w for w in ws if w > 1]
    e = math.lcm(*vd)
    units = [t for t in range(1, e + 1) if math.gcd(t, e) == 1]
    M = set(units)
    for q in primes(n):
        s, x = set(), 1 % e
        while x not in s: s.add(x); x = x * q % e
        M &= s
    c = {}
    for g, ch in zip(itertools.product(*[range(a) for a in inv]), word):
        h = tuple(g[j] % ws[j] for j in range(len(inv)) if ws[j] > 1)
        c[h] = c.get(h, 0) + {"+": 1, "-": -1, "0": 0}[ch]
    return all(c.get(tuple(t * x % m for x, m in zip(h, vd)), 0) == val for t in M for h, val in c.items())
rows = []
for name, inv in GROUPS.items():
    v = math.prod(inv)
    sets = {}
    for line in open(os.path.join(VAL, f"all_{name}.txt")):
        if line.startswith("group"): continue
        k, lam, w = line.split(); sets.setdefault((int(k), int(lam)), []).append(w)
    for k in range(1, v + 1):
        for lam in range(-k, k):
            n = k - lam
            if n <= 0: continue
            s2 = n + lam * v
            if s2 < 0: continue
            s = math.isqrt(s2)
            if s * s != s2 or s > k or (k - s) % 2: continue
            if math.gcd(v, n) == 1: continue
            us, ws = split(inv, n)
            if math.prod(us) == 1 or math.prod(ws) == 1: continue
            listed = sets.get((k, lam), [])
            want = 2 * sum(mfixed(inv, n, w) for w in listed)
            out = subprocess.run([IND, str(k), str(lam), ",".join(map(str, inv)), "--nosym", "--all", "--sec", "60"] + MODE,
                                 capture_output=True, text=True).stdout
            res = [l for l in out.splitlines() if l.startswith("RESULT")][0].split("\t")
            got = 0
            if res[1] == "exists":
                got = int(res[4].split("sols ")[1].split(";")[0])
            ok = (res[1] in ("exists", "none")) and got == want
            rows.append((name, k, lam, len(listed), want, res[1], got, ok))
            print(name, k, lam, "listed", len(listed), "Mfixed x2", want, "ind", res[1], got, "OK" if ok else "MISMATCH", res[2], flush=True)
print("parameter sets", len(rows), "with sets", sum(1 for r in rows if r[3]), "agree", sum(r[7] for r in rows))
