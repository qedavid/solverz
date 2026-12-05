# Product controls with n' = 16 and 2 | |W|: a +-1 perfect array M on Z6 x Z6 (n = 36, found by local search),
# times the Z2 x Z2 Hadamard array (-1 + a + b + ab) and times CW(7,4) on Z7. Writes object-format files for ctl.py.
import itertools, random, math, sys
random.seed(1)
def autoc(D, grp):
    el = list(itertools.product(*[range(g) for g in grp]))
    idx = {x: i for i, x in enumerate(el)}
    out = {}
    for g in el:
        out[g] = sum(D[x] * D[tuple((a + b) % m for a, b, m in zip(x, g, grp))] for x in el)
    return out
def search(grp, tries=200, steps=20000):
    el = list(itertools.product(*[range(g) for g in grp]))
    for t in range(tries):
        D = {x: random.choice((-1, 1)) for x in el}
        def cost(D): return sum(c * c for g, c in autoc(D, grp).items() if any(g))
        c = cost(D)
        for s in range(steps):
            x = random.choice(el); D[x] = -D[x]; c2 = cost(D)
            if c2 <= c or random.random() < math.exp((c - c2) / 8.0): c = c2
            else: D[x] = -D[x]
            if c == 0: return D
    return None
M = search([6, 6], tries=50, steps=3000)
assert M is not None
print("found M on Z6xZ6")
H = {(0, 0): -1, (0, 1): 1, (1, 0): 1, (1, 1): 1}
cw = {0: -1, 1: 1, 2: 1, 4: 1}
cw7 = {x: cw.get(x, 0) for x in range(7)}
assert all(sum(cw7[x] * cw7[(x + g) % 7] for x in range(7)) == (4 if g == 0 else 0) for g in range(7))
def write(path, grp, D, v, k, lam):
    with open(path, "w") as f:
        f.write("C" + "xC".join(map(str, grp)) + " (%d,%d,%d)\n" % (v, k, lam))
        for x, val in D.items():
            if val: f.write(" ".join(map(str, x)) + " " + ("+" if val > 0 else "-") + "\n")
P1 = {(a, b, c, d): M[(a, b)] * H[(c, d)] for (a, b) in M for (c, d) in H}
write("prod_M36_H4.txt", [6, 6, 2, 2], P1, 144, 144, 0)
P2 = {(a, b, c): M[(a, b)] * cw7[c] for (a, b) in M for c in range(7)}
write("prod_M36_CW74.txt", [6, 6, 7], P2, 252, 144, 0)
write("M36.txt", [6, 6], M, 36, 36, 0)
