# Independent re-run of the weave search on (Z_5 x Z_5) x Z_7, n = 100 (rows N7230, N7256, control N7242).
# Model (re-derived): D(u,x) = (Delta(x) - sum_L W_L(x))/5 + sum_L W_L(x)[L(u) = j_L], W_L in the 42 objects
# (+-2[x], +-C[x], +-C^(-1)[x]), Delta = a + W0 with W0 centred at 0 and sign e0.
# Differences from weave57.py: all 625 translation-normalised line configurations (no scaling reduction),
# directions in another order, allowed tuples tested per coset at the leaves as well. No cap.
import itertools, sys, numpy as np
p, w = 5, 7
DIRS = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]
C = {0: -1, 1: 1, 2: 1, 4: 1}
OBJ = []
for x in range(w):
    for sg in (1, -1):
        v = [0]*w; v[x] = 2*sg; OBJ.append(v)
        for inv in (1, -1):
            v = [0]*w
            for d, c in C.items(): v[(x + inv*d) % w] = sg*c
            OBJ.append(v)
OBJ = np.array(OBJ, dtype=np.int64)
assert len({tuple(r) for r in OBJ}) == 42
U = list(itertools.product(range(p), repeat=2))
ALL = np.array(list(itertools.product(range(-2, 3), repeat=7)), dtype=np.int64)  # (W0, W_1..W_6) at one coset
def allowed_mask(js, a):
    inc = np.array([[1 if (d[0]*u[0] + d[1]*u[1]) % p == js[i] else 0 for i, d in enumerate(DIRS)] for u in U])
    num = a + ALL[:, 0] - ALL[:, 1:].sum(1)
    ok = num % 5 == 0
    c0 = num // 5
    vals = c0[:, None] + ALL[:, 1:] @ inc.T          # (tuples, 25)
    ok &= (np.abs(vals) <= 1).all(1)
    return ok
def enc(t): # base-5 code of a prefix tuple with entries in [-2,2]
    c = 0
    for v in t: c = c*5 + (v + 2)
    return c
def search(js, a, e0):
    ok = allowed_mask(js, a)
    A = ALL[ok]
    if len(A) == 0: return 0
    pref = []
    for j in range(1, 8):
        s = np.zeros(5**j, dtype=bool)
        codes = np.zeros(len(A), dtype=np.int64)
        for t in range(j): codes = codes*5 + (A[:, t] + 2)
        s[codes] = True; pref.append(s)
    W0s = [OBJ[i] for i in range(42) if OBJ[i].sum() == 2*e0 and OBJ[i][0] != 0 and (abs(OBJ[i][0]) == 2 or OBJ[i][0] == -e0)]
    found = 0
    for W0 in W0s:
        code0 = W0 + 2                                 # per-coset prefix codes, shape (7,)
        if not pref[0][code0].all(): continue
        stack = [(1, code0, [W0])]
        while stack:
            j, codes, cols = stack.pop()
            if j == 7:
                # leaf: full check of D in {0,+-1} directly from the model
                Wm = np.array(cols[1:]); Delta = a + cols[0]
                inc = np.array([[1 if (d[0]*u[0] + d[1]*u[1]) % p == js[i] else 0 for i, d in enumerate(DIRS)] for u in U])
                num = Delta - Wm.sum(0)
                if (num % 5).any(): continue
                Dm = num[None, :]//5 + inc @ Wm
                if (np.abs(Dm) <= 1).all(): found += 1; return found
                continue
            nc = codes[None, :]*5 + (OBJ + 2)            # (42, 7)
            good = pref[j][nc].all(1)
            for i in np.nonzero(good)[0]:
                stack.append((j+1, nc[i], cols + [OBJ[i]]))
    return found
if __name__ == '__main__':
    for a, e0, name in ((1, 1, 'N7242 control (O235)'), (1, -1, 'N7230'), (2, -1, 'N7256'), (2, 1, 'N7274'), (3, -1, 'N7302')):
        hits = 0
        for js4 in itertools.product(range(p), repeat=4):
            js = (0, 0) + js4
            hits += 1 if search(js, a, e0) else 0
        print(f'{name}: a={a} e0={e0:+d} s={5*(7*a+2*e0)}: configurations with a solution {hits} of 625', flush=True)
