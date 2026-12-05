"""R138: decode the Lean masks of the sets behind Props 7.4-7.7 and compare with the sets printed in the paper."""
import re
from pathlib import Path
from itertools import product
L = Path(__file__).resolve().parents[2] / "lean/SignedDifferenceSets"

def masks(path, ns=None):
    t = (L / path).read_text(encoding="utf-8")
    if ns:
        i = t.index(f"namespace SignedDifferenceSets.SetRows.{ns}"); j = t.index(f"end SignedDifferenceSets.SetRows.{ns}")
        t = t[i:j]
    p = int(re.search(r"def plus : ℕ :=\s*(0x[0-9a-f]+)", t).group(1), 16)
    n = int(re.search(r"def minus : ℕ :=\s*(0x[0-9a-f]+)", t).group(1), 16)
    sds = re.search(r"def sds[^\n]*\n?[^\n]*", t).group(0)
    return p, n, sds

def decode(p, n, dims):
    D = {}
    for x in product(*[range(d) for d in dims]):
        i = 0
        for a, d in zip(x, dims): i = i * d + a      # index (g,h) = h + |H| g, right-nested products
        if p >> i & 1: D[x] = 1
        elif n >> i & 1: D[x] = -1
    return D

def orb(u, x, v):
    o, y = set(), x % v
    while y not in o: o.add(y); y = y * u % v
    return o

def translates_equal(A, B, dims, units):
    """is A = +-[g] B^(t) for some g, t?"""
    for t in units:
        Bt = {tuple(t * a % d for a, d in zip(x, dims)): c for x, c in B.items()}
        for g in product(*[range(d) for d in dims]):
            S = {tuple((a + b) % d for a, b, d in zip(x, g, dims)): c for x, c in Bt.items()}
            if S == A: return (1, t, g)
            if {x: -c for x, c in S.items()} == A: return (-1, t, g)
    return None

# 7.4(a)
plus = {0:[10,12,13,20,27,40,41,45],1:[3,12,17,26,27,41],2:[20,31,38,40,41,47],3:[3,7,13,14,19,20,21,24,26,33,42,47],
        4:[5,12,17,20,24,27,31,45],5:[5,7,13,17,21,28,35,38,40,41],6:[5,10,13,14,17,27,28,33,35,42]}
minus = {0:[5,6,7,14,17,28,34,48],1:[14,21,24,33,35,48],2:[17,21,26,28,34,42],3:[5,12,17,40,48],4:[3,6,7,10,35,38,40,42],5:[6,12,31],6:[34,45,47]}
P = {(i, j): 1 for i in plus for j in plus[i]}; P.update({(i, j): -1 for i in minus for j in minus[i]})
p, n, s = masks("SetRows/Big/Part76.lean", "N31752"); print(s)
print("7.4(a) printed == Lean N31752:", decode(p, n, (7, 49)) == P)
# 7.4(b)
t = (L / "Multipliers/CW91.lean").read_text(encoding="utf-8")
p = int(re.search(r"def plus : ℕ := (0x[0-9a-f]+)", t).group(1), 16); n = int(re.search(r"def minus : ℕ := (0x[0-9a-f]+)", t).group(1), 16)
A = {1:1, 2:1, 4:1, 0:-1}; B = {j:1 for j in (0,1,3,4,5,10)}; B.update({j:-1 for j in (2,7,9)})
P = {(i, j): A[i] * B[j] for i in A for j in B}
print("7.4(b) printed == Lean CW91:", decode(p, n, (7, 13)) == P)
# 7.5
p, n, s = masks("SetRows/Big/Part58.lean", "N21455"); print(s)
P = {}
for x in [0,1,6,10,13,15,95,133]: P.update({(y,): 1 for y in orb(17, x, 285)})
for x in [5,7,19,30,57]: P.update({(y,): -1 for y in orb(17, x, 285)})
Dl = decode(p, n, (285,)); print("7.5 printed == Lean N21455:", Dl == P)
if Dl != P: print("   equivalent (sign, t, g):", translates_equal(Dl, P, (285,), [t for t in range(1, 285) if __import__('math').gcd(t, 285) == 1]))
# 7.6
p, n, s = masks("Answer/N11602.lean"); print(s)
P = {}
for x in [0,6,12,21,31]: P.update({(y,): 1 for y in orb(38, x, 217)})
P.update({(y,): -1 for y in orb(38, 3, 217)})
Dl = decode(p, n, (217,)); print("7.6 printed == Lean N11602:", Dl == P)
if Dl != P: print("   equivalent (sign, t, g):", translates_equal(Dl, P, (217,), [t for t in range(1, 217) if __import__('math').gcd(t, 217) == 1]))
# 7.7
def add(D, x, c): D[x] = D.get(x, 0) + c
P = {}
for i in range(6): add(P, (i, 5 * i % 6), 1)
for j in range(6): add(P, (5, j), 1)
add(P, (5, 1), -3)
p, n, s = masks("Answer/N170.lean"); print("7.7(a) printed == Lean N170:", decode(p, n, (6, 6)) == P)
dims = (2, 2, 4, 4); P = {}
for g, w in [((0,0,0,1), (0,1,0,0)), ((0,0,1,0), (1,0,0,0)), ((0,0,1,1), (1,1,0,0))]:
    for i in range(4):
        x = tuple(i * a % d for a, d in zip(g, dims)); add(P, x, 1); add(P, tuple((a + b) % d for a, b, d in zip(x, w, dims)), 1)
add(P, (0,0,0,0), -4)
p, n, s = masks("Answer/N672.lean"); Dl = decode(p, n, dims); print("7.7(b) printed == Lean N672:", Dl == P)
