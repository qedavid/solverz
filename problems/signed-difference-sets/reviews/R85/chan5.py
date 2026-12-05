# W1 check: all Y : H -> Z[zeta_5] (H = Z_7, Z_9, Z_3^2, Z_4, ...) with Y Y* = N*delta exactly in Z[zeta_5].
# Elements of Z[zeta_5] as 5-tuples mod (1+z+z^2+z^3+z^4), canonical in basis 1..z^3. Exhaustive DFS, no cap.
# Normalisation: Y(0) != 0 is NOT assumed; instead the first nonzero position is reduced modulo the 10 units +-z^j.
import sys, itertools, cmath, math
Z5 = [cmath.exp(2j*math.pi*k/5) for k in range(1, 5)]
def canon(c):  # c: list of 5 ints (coeff of z^0..z^4) -> 4-tuple basis 1..z^3
    return tuple(c[i] - c[4] for i in range(4))
def mul(a, b):
    c = [0]*5
    for i in range(4):
        if a[i]:
            for j in range(4):
                c[(i+j) % 5] += a[i]*b[j]
    return canon(c)
def conj(a):  # z -> z^4
    c = [0]*5
    for i in range(4): c[(-i) % 5] += a[i]
    return canon(c)
def add(a, b): return tuple(x+y for x, y in zip(a, b))
def emb(a): return [sum(a[i]*z**i for i in range(4)) for z in Z5]
ZERO = (0, 0, 0, 0)
def alphabet(N):
    out = []
    for a in itertools.product(range(-6, 7), repeat=4):
        e = emb(a)
        if all(abs(x)**2 <= N + 1e-9 for x in e): out.append((a, [abs(x)**2 for x in e]))
    return out
UNITS = []
for j in range(5):
    for s in (1, -1):
        c = [0]*5; c[j] = s; UNITS.append(canon(c))
def group(spec):
    mods = [int(x) for x in spec.split('x')]
    els = list(itertools.product(*[range(m) for m in mods]))
    idx = {g: i for i, g in enumerate(els)}
    addg = [[idx[tuple((a+b) % m for a, b, m in zip(g, h, mods))] for h in els] for g in els]
    return els, addg
def run(spec, N):
    els, addg = group(spec); h = len(els)
    alph = alphabet(N)
    print(f'{spec} N={N}: alphabet {len(alph)} elements with every |sigma(a)|^2 <= {N}')
    # canonical reps of first nonzero value under units
    def rep(a): return min(mul(u, a) for u in UNITS)
    firsts = sorted({rep(a) for a, _ in alph if a != ZERO})
    sols = []
    Y = [ZERO]*h
    def check():
        for d in range(1, h):
            acc = ZERO
            for x in range(h):
                if Y[x] != ZERO and Y[addg[x][d]] != ZERO:
                    acc = add(acc, mul(Y[x], conj(Y[addg[x][d]])))
            if acc != ZERO: return False
        acc = ZERO
        for x in range(h): acc = add(acc, mul(Y[x], conj(Y[x])))
        return acc == (N, 0, 0, 0)
    def rec(x, rem, started):
        if x == h:
            if started and all(abs(r) < 1e-7 for r in rem) and check(): sols.append(list(Y))
            return
        if not started:
            # option: zero here
            rec(x+1, rem, False)
            for a in firsts:
                e = [abs(t)**2 for t in emb(a)]
                if all(ei <= ri + 1e-7 for ei, ri in zip(e, rem)):
                    Y[x] = a; rec(x+1, [ri-ei for ri, ei in zip(rem, e)], True); Y[x] = ZERO
            return
        rec(x+1, rem, True)
        for a, e in alph:
            if a == ZERO: continue
            if all(ei <= ri + 1e-7 for ei, ri in zip(e, rem)):
                Y[x] = a; rec(x+1, [ri-ei for ri, ei in zip(rem, e)], True); Y[x] = ZERO
    rec(0, [float(N)]*4, False)
    # classify: unit times integer vector?
    def is_int(a): return a[1] == a[2] == a[3] == 0
    integral = [s for s in sols if any(all(is_int(mul(conj(u), y)) for y in s) for u in UNITS)]
    print(f'  {len(sols)} solutions (first nonzero entry normalised by the 10 units); unit x integer: {len(integral)}; other: {len(sols)-len(integral)}')
    others = [s for s in sols if s not in integral]
    for s in others[:6]: print('   non-integral example:', s)
    return sols, integral
if __name__ == '__main__':
    for arg in sys.argv[1:]:
        spec, N = arg.split(','); run(spec, int(N))
