# Own recomputation of the Lemma Q and Corollary OU columns of status.tsv (notes.md s.2), t in [T0, T1].
# Compares, row by row (parameter set, group type), with the certificate column of status.tsv.
import sys, math
from fractions import Fraction
sys.path.insert(0, '.')
import lowprio
from r136nt import factor, mult_order, divisors_from, abelian_groups, exponent
T0, T1, TSV = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
_ord = {}
def ordpp(q):
    if q not in _ord: _ord[q] = mult_order(2, q)
    return _ord[q]
def ord2(d, fd):
    o = 1
    for p, e in fd.items(): x = ordpp(p ** e); o = o * x // math.gcd(o, x)
    return o
def lemma_q(t, mp, mm, w0, w1):
    R = 2 ** t; w = w0 * w1; cls = {}
    for side, f in ((0, factor(w0)), (1, factor(w1))):
        for p, e in f.items():
            o = ordpp(p); j = (o & -o).bit_length() - 1
            cls.setdefault(j, []).append((side, p ** e))
    for j, lst in cls.items():
        if j == 0: continue
        q = math.prod(x for _, x in lst); sides = {s for s, _ in lst}
        if len(sides) == 2: return True
        if sides == {0} and q * R > mp * w0: return True
        if sides == {1} and mm * w1 + R * q > w: return True
    return False
def ou(t, m, w, k, g):
    n, R = 4 ** t, 2 ** t; e = exponent(g); fe = factor(e); A = (n + R) // 2
    pp = {}
    for c in g:
        p = min(factor(c)); pp.setdefault(p, []).append(round(math.log(c, p)))
    for third, total in ((m, k), (w - n - m, 2 * w - k)):
        M = max(A, third)
        if ord2(e, fe) <= M: continue
        good = []
        for d in divisors_from(fe):
            if ord2(d, factor(d) if d > 1 else {}) <= M: good.append(d)
        mx = [d for d in good if not any(d2 != d and d2 % d == 0 for d2 in good)]
        bound = Fraction(0)
        for d in mx:
            fd = factor(d) if d > 1 else {}
            size = math.prod(p ** sum(min(l, fd.get(p, 0)) for l in ls) for p, ls in pp.items())
            I = w // size
            bound += Fraction(total, I) + R * (1 - Fraction(1, I))
        if bound < total: return True
    return False
def canon(gs):
    return tuple(sorted(gs))
tab = {}
for line in open(TSV).read().splitlines()[1:]:
    c = line.split("\t")
    if not (T0 <= int(c[0]) <= T1): continue
    grp = canon(int(x.strip()[1:]) for x in c[9].split(" x "))
    kind = "Q" if c[13].startswith("Lemma Q") else ("OU" if c[13].startswith("OU") else "other")
    tab[(int(c[0]), int(c[4]), grp)] = (kind, c[12])
mine = {}; nsets = 0
for t in range(T0, T1 + 1):
    n, R = 4 ** t, 2 ** t
    for m in divisors_from(factor(n - 1)):
        mp, mm = math.gcd(m, R + 1), math.gcd(m, R - 1); assert mp * mm == m
        w0 = 2 ** (t - 1) * ((R + 1) // mp) + mm; w1 = 2 ** (t - 1) * ((R - 1) // mm) + mp
        w = n * (n - 1) // (4 * m) + n + m; assert w == w0 * w1 and (n * (n - 1)) % (4 * m) == 0
        k = n + 2 * m; nsets += 1
        q = lemma_q(t, mp, mm, w0, w1)
        for g in abelian_groups(factor(w)):
            kind = "Q" if q else ("OU" if ou(t, m, w, k, g) else "other")
            mine[(t, 2 * w, canon(g))] = kind
    print(f"t={t} done", flush=True)
miss = [x for x in mine if x not in tab] + [x for x in tab if x not in mine]
diff = [(x, mine[x], tab[x]) for x in mine if x in tab and mine[x] != tab[x][0]]
from collections import Counter
print(f"t = {T0}..{T1}: {nsets} parameter sets, {len(mine)} (set, group) rows mine, {len(tab)} in status.tsv")
print("rows in one list only:", miss[:10], len(miss))
print("verdict differences:", diff[:10], len(diff))
for t in range(T0, T1 + 1):
    cm = Counter(v for x, v in mine.items() if x[0] == t)
    print(t, dict(cm))
