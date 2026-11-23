# Independent check of Rule D (contrast Angle 1). Part 1: D4 on rows with my own column enumeration (all columns
# in [-p,p]^p, entries congruent mod p, sum p*d; gain = any entry minus d; cost = sum (a-d)^2 / p).
# Part 2: on every stored set in scope, the facts D uses: columns constant mod p, Z_L rigid with sign eps_L,
# s/p = m*sum eps (mod p), per-line totals (gain eps(p-1)m at j_L, cost (p-1)m^2), D1 per column.
import os, re, csv, math, itertools, sys
from collections import Counter
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
def sc(p, w):
    if w <= 2: return True
    if math.gcd(p, w) > 1: return False
    x = 1
    for _ in range(w):
        x = x*p % w
        if x == w-1: return True
        if x == 1: return False
    return False
def primes(m):
    out = []; d = 2
    while d*d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: out.append(m)
    return out
COLS = {}
def col_opts(p, d):
    # every column a in [-p,p]^p with entries congruent mod p and sum p*d, by value counts per residue class
    if (p, d) in COLS: return COLS[(p, d)]
    out = set()
    for rho in range(p):
        vals = [x for x in range(-p, p+1) if (x - rho) % p == 0]
        for cnt in itertools.product(range(p+1), repeat=len(vals)):
            if sum(cnt) != p or sum(c*x for c, x in zip(cnt, vals)) != p*d: continue
            cost = sum(c*(x-d)**2 for c, x in zip(cnt, vals))
            for c, x in zip(cnt, vals):
                if c: out.add((x-d, cost//p))
    COLS[(p, d)] = out
    return out
def feasible(p, m, deltas, eps):
    tg, tc = eps*(p-1)*m, (p-1)*m*m
    st = {(0, 0)}
    for d in deltas:
        if abs(d) > p: return False
        st = {(g+dg, c+dc) for (g, c) in st for (dg, dc) in col_opts(p, d) if c+dc <= tc}
    return (tg, tc) in st
def rule_d4(v, k, lam, grp, verbose=False):
    n = k - lam; s = math.isqrt(n + lam*v)
    if s*s != n + lam*v: return None
    res = []
    for p in (3, 5, 7):
        sy = [p**max(e for e in range(0, 9) if x % p**e == 0) for x in grp]
        if sorted(q for q in sy if q > 1) != [p, p]: continue
        if n % (p*p) or (n//(p*p)) % p == 0: continue
        m = math.isqrt(n//(p*p))
        if m*m != n//(p*p): continue
        Vm = [x//q for x, q in zip(grp, sy)]; w = math.lcm(*Vm); nV = v//(p*p)
        if not sc(p, w) or not all(sc(q, p) for q in primes(m)): continue
        if not (math.gcd(m, v) == 1 and all(sc(q, w) for q in primes(m))): continue
        alive = []
        for e0 in (1, -1):
            if (s//p - e0*m) % nV: continue
            a = (s//p - e0*m)//nV
            deltas = [a]*(nV-1) + [a+e0*m]
            pos, neg = feasible(p, m, deltas, 1), feasible(p, m, deltas, -1)
            for P in range(p+2):
                if (s//p - m*(2*P-p-1)) % p: continue
                if (P > 0 and not pos) or (P < p+1 and not neg): continue
                alive.append((a, e0, P))
            if verbose: print(f'   ({v},{k},{lam}) {grp} p={p} m={m} |V|={nV} s={s} a={a} e0={e0:+d} pos={pos} neg={neg} alive={alive}')
        res.append((p, m, nV, s, alive))
    return res
def part1():
    KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d, ]+)\]\)")
    tally = Counter(); rows = {}
    for r in csv.DictReader(open(os.path.join(WT, 'instances.csv'), encoding='utf-8')):
        mm = KEY.match(r['key']); v, k, lam = int(mm[1]), int(mm[2]), int(mm[3]); grp = [int(x) for x in mm[4].split(',')]
        out = rule_d4(v, k, lam, grp, verbose=r['id'] in ('N12604', 'N12605', 'N12704', 'N12705', 'N12632', 'N12633'))
        if not out: continue
        dead = any(not al for (_, _, _, _, al) in out)
        tally[(r['status'], dead)] += 1
        if dead and r['status'] != 'none': rows[r['id']] = (r['key'], r['status'])
    print('Part 1 tally (status, dead by D4 on rigid-Delta rows):', dict(tally))
    print('  dead and not none:', rows)
HDR = re.compile(r"^(C\d+(?:xC\d+)*)\s*\((\d+),(\d+),(-?\d+)\)")
def part2():
    odir = os.path.join(WT, 'objects'); n_in = 0; bad = Counter()
    for fn in sorted(os.listdir(odir), key=lambda s: (len(s), s)):
        if not re.match(r'O\d+\.txt$', fn): continue
        L = [l.strip() for l in open(os.path.join(odir, fn), encoding='utf-8') if l.strip()]
        mm = HDR.match(L[0])
        if not mm: continue
        mods = [int(x[1:]) for x in mm[1].split('x')]; v, k, lam = int(mm[2]), int(mm[3]), int(mm[4]); n = k - lam
        D = {}
        for l in L[1:]:
            t = l.split(); D[tuple(int(x) % mods[i] for i, x in enumerate(t[:-1]))] = 1 if t[-1] == '+' else -1
        s = sum(D.values())
        for p in (3, 5, 7):
            sy = [p**max(e for e in range(0, 9) if x % p**e == 0) for x in mods]
            if sorted(q for q in sy if q > 1) != [p, p]: continue
            if n % (p*p) or (n//(p*p)) % p == 0: continue
            m = math.isqrt(n//(p*p))
            if m*m != n//(p*p): continue
            Vm = [x//q for x, q in zip(mods, sy)]; w = math.lcm(*Vm)
            if not sc(p, w) or not all(sc(q, p) for q in primes(m)): continue
            n_in += 1
            Vel = list(itertools.product(*[range(q) for q in Vm]))
            X0 = Counter(); Dex = {}
            for g, sg in D.items():
                e = tuple(g[i] % sy[i] for i in range(len(mods)) if sy[i] > 1)
                x = tuple(g[i] % Vm[i] for i in range(len(mods)))
                X0[x] += sg; Dex[(e, x)] = sg
            if any(X0[x] % p for x in Vel): bad['X0 not div p'] += 1; continue
            Delta = {x: X0[x]//p for x in Vel}
            dirs = [(1, a) for a in range(p)] + [(0, 1)]
            epss = []
            for (d0, d1) in dirs:
                F = {(j, x): 0 for j in range(p) for x in Vel}
                for (e, x), sg in Dex.items(): F[((d0*e[0] + d1*e[1]) % p, x)] += sg
                if any((F[(j, x)] - F[(0, x)]) % p for j in range(p) for x in Vel): bad['column not const mod p'] += 1
                Z = [sum(F[(j, x)] for x in Vel) for j in range(p)]
                base = sorted(Counter(Z).items(), key=lambda t: -t[1])[0][0]
                spikes = [j for j in range(p) if Z[j] != base]
                if len(spikes) != 1 or abs(Z[spikes[0]] - base) != p*m: bad['Z_L not rigid'] += 1; continue
                jL = spikes[0]; eps = 1 if Z[jL] > base else -1; epss.append(eps)
                gain = sum(F[(jL, x)] - Delta[x] for x in Vel)
                cost = sum((F[(j, x)] - Delta[x])**2 for j in range(p) for x in Vel)
                if gain != eps*(p-1)*m or cost != p*(p-1)*m*m: bad['line totals'] += 1
                for x in Vel:
                    col = [F[(j, x)] for j in range(p)]
                    if any(abs(c) > p for c in col): bad['box'] += 1
                    e_ = [c - Delta[x] for c in col]
                    if any(sum(t*t for t in e_) < p*Delta[x]*e_[i] for i in range(p)): bad['D1'] += 1
                    if (e_[jL], sum(t*t for t in e_)//p) not in col_opts(p, Delta[x]): bad['column type missing'] += 1
            if len(epss) == p+1 and (s//p - m*sum(epss)) % p: bad['congruence'] += 1
            rig = math.gcd(m, v) == 1 and all(sc(q, w) for q in primes(m))
            dv = sorted(Counter(Delta.values()).items())
            print(f'  {fn[:-4]} {mods} ({v},{k},{lam}) p={p} m={m} s={s} signs={epss} Delta counts={dv} rigid-Delta={rig}')
    print('Part 2: stored sets in scope', n_in, 'failures', dict(bad))
part1(); part2()
