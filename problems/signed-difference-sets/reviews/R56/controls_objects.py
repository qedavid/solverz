# Step 3a: Thm 3.4's conclusion on every known set in objects/ whose channels meet the hypotheses.
import os, re, sys, math, glob, time
from chan import Split, weight_check, multiplier_holds
OBJ = r'problems/signed-difference-sets/objects'
MAXPAIRS = 400   # cap on (t) per character, spread evenly
def load(path):
    L = open(path, encoding='utf-8').read().split('\n')
    m = re.match(r'(\S+) \((\d+),(\d+),(-?\d+)\)', L[0])
    inv = [int(x[1:]) for x in m.group(1).split('x')]
    D = {}
    for line in L[1:]:
        p = line.split()
        if not p: continue
        D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == '+' else -1
    return inv, int(m.group(2)), int(m.group(3)), int(m.group(4)), D
def is_sds(inv, k, lam, D):
    if len(D) != k: return False
    acc = {}
    for x, s in D.items():
        for y, r in D.items():
            d = tuple((a - b) % m for a, b, m in zip(x, y, inv))
            acc[d] = acc.get(d, 0) + s * r
    v = math.prod(inv)
    if lam != 0 and len(acc) != v: return False
    return all(c == (k if not any(d) else lam) for d, c in acc.items())
print('object | group | (v,k,lam) | n | U | V | chars | pairs (chi,t) tested | t acting nontrivially | violations | non-admissible t failing/tested | t = 1 mod u with unit 1 confirmed')
tot = [0, 0, 0]
files = sorted(glob.glob(OBJ + '/O*.txt'), key=lambda p: int(re.findall(r'O(\d+)', p)[-1]))
for f in files:
    name = os.path.basename(f)[:-4]
    inv, v, k, lam, D = load(f)
    n = k - lam
    sp = Split(inv, n)
    if not sp.P: print(f'{name} | {inv} | ({v},{k},{lam}) | {n} | - | - | na: gcd(v,n)=1'); continue
    if sp.V == 1: print(f'{name} | {inv} | ({v},{k},{lam}) | {n} | {sp.U} | 1 | na: V trivial'); continue
    assert math.prod(inv) == v
    if not is_sds(inv, k, lam, D): print(f'{name} NOT AN SDS by my check'); continue
    nch = pairs = nontriv = viol = badfail = badtest = unit_t = 0
    t0 = time.time()
    for c, u, ex in sp.characters():
        X = sp.channel(D, ex, u); nch += 1
        if sp.V <= 400 and not weight_check(sp, X, u): print(f'{name} channel {c}: XX^(-1) != n'); viol += 1
        m, T = sp.admissible(u)
        step = max(1, len(T) // MAXPAIRS)
        for t in T[::step]:
            pairs += 1
            if t % m != 1: nontriv += 1
            r = multiplier_holds(sp, X, u, t)
            if r is None:
                viol += 1; print(f'  VIOLATION {name} chi={c} u={u} t={t} mod {m}')
            elif t % u == 1:
                unit_t += 1
                if not (r[0] == 1 and r[1] == 0): viol += 1; print(f'  UNIT VIOLATION {name} chi={c} t={t} {r}')
        Tset = set(T)
        bad = [t for t in range(2, m) if math.gcd(t, m) == 1 and t not in Tset][:5]
        for t in bad:
            badtest += 1
            if multiplier_holds(sp, X, u, t) is None: badfail += 1
        if time.time() - t0 > 120: print(f'  {name}: time cap after {nch} characters'); break
    tot[0] += pairs; tot[1] += nontriv; tot[2] += viol
    print(f'{name} | {inv} | ({v},{k},{lam}) | {n} | {sp.uinv} | {sp.vinv} | {nch} | {pairs} | {nontriv} | {viol} | {badfail}/{badtest} | {unit_t}', flush=True)
print('TOTAL pairs', tot[0], 'nontrivial t', tot[1], 'violations', tot[2])
