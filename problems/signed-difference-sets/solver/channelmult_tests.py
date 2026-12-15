"""Controls for Tests/ChannelMultiplier.lean: the line contractions of stored sets onto ZMod (p r).

For a set on Z_p^2 x Z_r (given as C{a}xC{b} with p | a, p | b), each line direction L of U = Z_p^2 gives
F(x) = sum of D over the fibre of x, x = CRT(L(u), v) in ZMod (p r). Prints Lean `def`s of the lists.
Usage: python solver/channelmult_tests.py
"""
import pathlib, re, sys

sys.stdout.reconfigure(encoding="utf-8")

ROOT = pathlib.Path(__file__).resolve().parents[1]
CASES = [("O25", 3, 7), ("O23", 3, 5), ("O235", 5, 7)]


def load(oid):
    lines = (ROOT / 'objects' / f'{oid}.txt').read_text().split('\n')
    fac = [int(x) for x in lines[0].split()[0].replace('C', '').split('x')]
    D = {}
    for ln in lines[1:]:
        t = ln.split()
        if t:
            D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == '+' else -1
    return fac, D


def contractions(oid, p, r):
    fac, D = load(oid)
    m = p * r
    ep = next(e for e in range(m) if e % p == 1 and e % r == 0)
    er = next(e for e in range(m) if e % p == 0 and e % r == 1)
    dirs = [(1, c) for c in range(p)] + [(0, 1)]
    out = []
    for L in dirs:
        F = [0] * m
        for g, s in D.items():
            u = [g[0] % p, g[1] % p]
            v = g[1] % r if fac[1] % r == 0 else g[0] % r
            j = (L[0] * u[0] + L[1] * u[1]) % p
            F[(ep * j + er * v) % m] += s
        out.append(F)
    return out


for oid, p, r in CASES:
    for i, F in enumerate(contractions(oid, p, r)):
        print(f"/-- `{oid}`, line {i}: its contraction onto `ZMod {p * r}`. -/")
        print(f"def f{oid}L{i} : List ℤ := {F}".replace(' ', '').replace('def', 'def ')
              .replace(':List', ' : List ').replace(':=', ' := '))
