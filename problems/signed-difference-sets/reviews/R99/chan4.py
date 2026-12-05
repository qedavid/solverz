"""Independent check of N4503/N4527 (Z_140, n = k - lam = 64), Tan-2026-style.
Z_140 = Z_4 x Z_35. Character Y -> i on the Z_4 factor maps D to X in Z[i][Z_35] with
X X^(-1) = n (lam*G vanishes), coefficients a+bi, |a|,|b| <= 2 (c = 1).
Multiplier t = 37 (1 mod 4, 2 mod 35; 2 | n only prime): X(2y + b) = u X(y), u a unit; translate b to 0.
Search all u in {1,-1,i,-j}, all orbit values, weight n, zero periodic correlation.
Usage: python chan4.py n [w]   (w = 35)."""
import sys, itertools
n = int(sys.argv[1]); w = int(sys.argv[2]) if len(sys.argv) > 2 else 35
units = [1, -1, 1j, -1j]
box = [complex(a, b) for a in range(-2, 3) for b in range(-2, 3)]
# orbits of y -> 2y on Z_w
seen, orbs = set(), []
for y in range(w):
    if y in seen: continue
    o, z = [], y
    while z not in seen:
        seen.add(z); o.append(z); z = 2 * z % w
    orbs.append(o)
print("orbit sizes", [len(o) for o in orbs])
sols = []
for u in units:
    live = [o for o in orbs if u ** len(o) == 1]
    def rec(i, rem, vals):
        if i == len(live):
            if rem != 0: return
            X = [0j] * w
            for o, c in zip(live, vals):
                v = c
                for y in o:
                    X[y] = v; v *= u
            for h in range(1, w):
                s = sum(X[(y + h) % w] * X[y].conjugate() for y in range(w))
                if abs(s) > 1e-9: return
            sols.append((u, X))
            return
        L = len(live[i])
        for c in box:
            wt = L * int(round(abs(c) ** 2))
            if wt <= rem:
                rec(i + 1, rem - wt, vals + [c])
    rec(0, n, [])
    print("u =", u, "live orbit sizes", [len(o) for o in live], "solutions so far", len(sols))
print("total solutions", len(sols))
for u, X in sols[:3]:
    print(u, [complex(round(z.real), round(z.imag)) for z in X])
