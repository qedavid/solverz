"""Independent derivation of the SDS linear systems for the curve classes, from DIRECT correlation (no cyclotomic
formula, no forms.npy). Per prime p = 1 mod 8 up to PMAX: classes by z^f -> zeta^k, lambda_m = sum_x D(x) D(x - g^m),
and X, Y, A, B from the cyclotomic numbers via S(2,2) = X + 2Yi, S(1,3) = A + B sqrt(-2) (the target's definitions,
computed here from own cyclotomic numbers). Per case (f parity, 2 quartic), 64(lambda_m - lambda_0) is fitted
as a rational linear form in (X, A, Y, B, q, 1) on 6 independent primes and checked on all others; then rref."""
import json, math, sys
import numpy as np
from fractions import Fraction as Fr
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
SYM = "-0+"

def primroot(p):
    fs = [d for d in range(2, p) if (p - 1) % d == 0 and all(d % e for e in range(2, int(d**.5) + 1))]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // d, p) != 1 for d in fs))

def classes(p, g):
    f = (p - 1) // 8
    z = pow(g, f, p)
    zk = {pow(z, k, p): k for k in range(8)}
    v = np.array([pow(x, f, p) for x in range(p)], dtype=np.int64)  # small p: plain pow
    cls = np.full(p, 8, dtype=np.int64)
    for val, k in zk.items(): cls[v == val] = k
    cls[0] = 8
    return cls

def data(p):
    g = primroot(p); cls = classes(p, g); f = (p - 1) // 8
    cyc = np.zeros((8, 8), dtype=np.int64)
    z = np.arange(1, p - 1)
    np.add.at(cyc, (cls[z], cls[z + 1]), 1)
    zeta = np.exp(2j * np.pi / 8)
    def S(a, b): return sum(cyc[i, j] * zeta ** ((a * i + b * j) % 8) for i in range(8) for j in range(8))
    s1, s2 = S(2, 2), S(1, 3)
    X, Y = round(s1.real), round(s1.imag / 2); A, B = round(s2.real), round(s2.imag / math.sqrt(2))
    assert X * X + 4 * Y * Y == p and A * A + 2 * B * B == p, p
    ind2 = next(k for k in range(8) if cls[2] == k)
    case = 2 * (f % 2) + (1 if ind2 % 4 == 2 else 0)
    gm = [pow(g, m, p) for m in range(8)]
    return dict(p=p, cls=cls, X=X, Y=Y, A=A, B=B, case=case, gm=gm)

def lam(d, pat):
    e = [SYM.index(ch) - 1 for ch in pat.replace("|", "")]
    ev = np.array(e[:8] + [e[8]], dtype=np.int64)
    Dv = ev[d["cls"]]
    p = d["p"]
    return [int(np.dot(Dv, np.roll(Dv, s))) for s in d["gm"]], int(np.count_nonzero(Dv))

def rref(rows, ncol=5):
    rows = [list(r) for r in rows]; piv = []; r = 0
    for col in range(ncol):
        k = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        rows[r] = [x / rows[r][col] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                rows[i] = [a - rows[i][col] * b for a, b in zip(rows[i], rows[r])]
        piv.append(col); r += 1
    incons = any(all(x == 0 for x in row[:ncol]) and row[ncol] != 0 for row in rows[r:])
    return rows[:r], piv, incons

def solve_exact(M, v):
    """M: list of 6-vectors (Fractions), v: values; solve via rref of augmented"""
    rows, piv, inc = rref([list(m) + [x] for m, x in zip(M, v)], 6)
    assert not inc and len(piv) == 6
    return [rows[i][6] for i in range(6)]

if __name__ == "__main__":
    pats = sys.argv[2:] if len(sys.argv) > 2 else sorted({c[0] for c in json.load(open("../signed-lehmer/curves.json"))})
    primes = [p for p in range(17, PMAX, 8) if all(p % q for q in range(2, int(p**.5) + 1))]
    D = [data(p) for p in primes]
    print("primes", len(primes), "per case", [sum(d["case"] == c for d in D) for c in range(4)],
          "X mod 4", {d["X"] % 4 for d in D}, "A mod 4", {d["A"] % 4 for d in D})
    NAMES = ["X", "A", "Y", "B", "q", "1"]
    out = {}
    for pat in pats:
        L = [lam(d, pat) for d in D]
        line = []
        for c in range(4):
            idx = [i for i, d in enumerate(D) if d["case"] == c]
            vec = lambda d: [Fr(d["X"]), Fr(d["A"]), Fr(d["Y"]), Fr(d["B"]), Fr(d["p"]), Fr(1)]
            # choose 6 independent primes
            chosen = []
            for i in idx:
                trial = chosen + [i]
                if len(rref([vec(D[j]) for j in trial], 6)[1]) == len(trial): chosen = trial
                if len(chosen) == 6: break
            eqs = []
            for m in range(1, 8):
                coef = solve_exact([vec(D[i]) for i in chosen], [Fr(64 * (L[i][0][m] - L[i][0][0])) for i in chosen])
                for i in idx:   # verify the form on all primes of the case
                    assert sum(a * b for a, b in zip(coef, vec(D[i]))) == 64 * (L[i][0][m] - L[i][0][0]), (pat, c, m, D[i]["p"])
                eqs.append(coef)
            rows, piv, inc = rref(eqs, 5)
            if inc: line.append(f"case {c}: inconsistent"); out[(pat, c)] = "incons"; continue
            dim = 5 - len(piv)
            txt = " ; ".join(" + ".join(f"{x}*{n}" for x, n in zip(r, NAMES) if x) + " = 0" for r in rows)
            line.append(f"case {c}: dim {dim}: {txt}")
            out[(pat, c)] = (dim, txt)
        print(pat); [print("   ", l) for l in line]; sys.stdout.flush()
