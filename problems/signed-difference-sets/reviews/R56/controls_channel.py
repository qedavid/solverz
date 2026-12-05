# Step 3c: Thm 3.4 itself, away from SDS: every X in Z[zeta_u][Z_w] (u in 2,3,4) with XX^(-1) = n, gcd(n, w) = 1,
# found by complete enumeration over the identity coefficient sum |X_h|^2 = n; then the conclusion for every
# admissible t, and unit 1 when t = 1 mod u. Includes q | u and q | n (e.g. u = 3, n = 3, 9, 12).
import itertools, math, sys, time
from chan import Split, reduce, mul, weight_check, multiplier_holds
LEAFCAP = 400000
class FakeSplit(Split):
    def __init__(self, w, n, u):
        self.inv = [w]; self.n = n; self.v = w; self.P = []
        self.uinv = [1]; self.vinv = [w]; self.U = 1; self.V = w; self.expU = 1; self.expV = w
        self.velems = [(h,) for h in range(w)]
def norm(c, u):
    raw = list(c) + [0] * (u - len(c))
    conj = [raw[(-j) % u] for j in range(u)]
    r = reduce(mul(raw, conj, u), u)
    assert not any(r[1:])
    return r[0]
print('u | V | n | X with XX^(-1)=n (complete?) | admissible t | (X,t) pairs | violations | non-adm t failing/tested')
T0 = time.time()
for u in (2, 3, 4):
    deg = len(reduce([0] * u, u))
    for w in (3, 5, 7, 9, 11, 13, 15):
        for n in range(2, 17):
            if math.gcd(n, w) != 1 or time.time() - T0 > 900: continue
            B = int(math.sqrt(4 * n / 3)) + 1
            els = {}
            for c in itertools.product(range(-B, B + 1), repeat=deg):
                N = norm(c, u)
                if 0 < N <= n: els.setdefault(N, []).append(c)
            sp = FakeSplit(w, n, u)
            m, T = sp.admissible(u)
            Tset = set(T); bad = [t for t in range(2, m) if math.gcd(t, m) == 1 and t not in Tset][:3]
            sols = pairs = viol = bf = bt = 0; leaves = [0]; complete = True
            X = {}
            def rec(h, rem):
                global sols, pairs, viol, bf, bt, complete
                if leaves[0] > LEAFCAP: complete = False; return
                if rem == 0:
                    leaves[0] += 1
                    Xraw = {g: list(a) + [0] * (u - len(a)) for g, a in X.items()}
                    if not weight_check(sp, Xraw, u): return
                    sols += 1
                    for t in T:
                        pairs += 1
                        r = multiplier_holds(sp, Xraw, u, t)
                        if r is None or (t % u == 1 and (r[0], r[1]) != (1, 0)):
                            viol += 1; print('  VIOLATION', u, w, n, X, t, r)
                    for t in bad:
                        bt += 1; bf += multiplier_holds(sp, Xraw, u, t) is None
                    return
                if h == w: return
                # translation: the first nonzero coefficient sits at 0 or the element is found from a translate
                rec(h + 1, rem)
                for N, lst in els.items():
                    if N <= rem:
                        for c in lst:
                            X[(h,)] = c; rec(h + 1, rem - N); del X[(h,)]
            rec(0, n)
            if sols or not complete:
                print(f'{u} | Z_{w} | {n} | {sols} ({"complete" if complete else "cut at leaf cap"}) | {len(T)} of {sum(1 for t in range(1, m + 1) if math.gcd(t, m) == 1)} | {pairs} | {viol} | {bf}/{bt}', flush=True)
print('seconds', round(time.time() - T0, 1))
