"""Brute force over w <= W (no Pell orbits): all integer solutions of the four family conditions, primality,
and the parity / divisibility remarks. L1: t^2-8w^2=1; L2: t^2-8w^2=49; S1: u^2-18w^2=7 (b=(4u-2)/9);
S2: u^2-18w^2=343 (b=(4u+14)/9); also the excluded variants t^2-8w^2 in {81, 225, 9} and u^2-18w^2=7*81."""
import sys, math
import numpy as np
from octic import is_prime
W = int(float(sys.argv[1])); CH = 10**7
EQ = {"L1": (8, 1), "L2": (8, 49), "S1": (18, 7), "S2": (18, 343),
      "L(c=9)": (8, 81), "L(c=-15)": (8, 225), "L(c=-3)": (8, 9), "S(c=9)": (18, 567)}
QOF = {"L1": lambda w: 9 + 64*w*w, "L2": lambda w: 441 + 64*w*w, "S1": lambda w: 25 + 64*w*w,
       "S2": lambda w: 1225 + 64*w*w, "L(c=9)": lambda w: 729 + 64*w*w, "L(c=-15)": lambda w: 2025 + 64*w*w,
       "L(c=-3)": lambda w: 81 + 64*w*w, "S(c=9)": lambda w: 2025 + 64*w*w}
for name, (k, c) in EQ.items():
    sols = []
    for a in range(0, W + 1, CH):
        w = np.arange(a, min(a + CH, W + 1), dtype=np.int64)
        v = k * w * w + c
        s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64)
        for d in (-1, 0, 1):
            ss = s + d; hit = ss * ss == v
            sols += [(int(x), int(y)) for x, y in zip(w[hit], ss[hit])]
    sols = sorted(set(sols))
    out = []
    for w, u in sols:
        q = QOF[name](w)
        if name.startswith("S"):   # need integer b: 4u -2 = 9b (S1, c=1) / 4u+14 = 9b (S2) / 4u-18 (c=9), u either sign
            off = {"S1": -2, "S2": 14, "S(c=9)": -18}[name]
            if not any((4 * sg * u + off) % 9 == 0 for sg in (1, -1)): continue
        pr = is_prime(q) if q < 3 * 10**24 else None
        out.append((w, q, pr, q % 9 == 0))
    print(name, "solutions w<=%g:" % W, len(out), "primes:", [q for w, q, pr, d in out if pr],
          "| all 9|q:", all(d for *_, d in out) if out else None,
          "| w parity of primes:", sorted({w % 2 for w, q, pr, d in out if pr}),
          "| 9|q for parity", {par: all(d for w, q, pr, d in out if w % 2 == par) for par in (0, 1)})
