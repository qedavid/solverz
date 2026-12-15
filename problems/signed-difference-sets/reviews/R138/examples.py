"""R138: recompute every example and printed set of Section 7 (Multipliers) of P2. Pure Python."""
from itertools import product
from math import gcd

def auto_ok(D, dims, n, lam):
    """D: dict elem(tuple)->coef on Z_dims. Check DD^(-1) = n + lam G."""
    els = list(product(*[range(d) for d in dims]))
    sup = [(x, c) for x, c in D.items() if c]
    for g in els:
        tot = 0
        for x, c in sup:
            y = tuple((a + b) % d for a, b, d in zip(x, g, dims))
            tot += c * D.get(y, 0)
        want = lam + (n if not any(g) else 0)
        if tot != want:
            return False
    return True

def mult(D, dims, t):
    return {tuple((t * a) % d for a, d in zip(x, dims)): c for x, c in D.items() if c}

def shift(D, dims, g):
    return {tuple((a + b) % d for a, b, d in zip(x, g, dims)): c for x, c in D.items() if c}

def is_mult(D, dims, t, sign=True):
    """Return list of (eps, g) with D^(t) = eps [g] D."""
    Dt = mult(D, dims, t)
    D0 = {x: c for x, c in D.items() if c}
    out = []
    for g in product(*[range(d) for d in dims]):
        S = shift(D0, dims, g)
        if S == Dt: out.append((1, g))
        if sign and {x: -c for x, c in S.items()} == Dt: out.append((-1, g))
    return out

def params(D, dims):
    v = 1
    for d in dims: v *= d
    k = sum(1 for c in D.values() if c); s = sum(D.values())
    return v, k, s

def inM(t, n, e):
    ps = [p for p in range(2, abs(n) + 1) if n % p == 0 and all(p % q for q in range(2, p))]
    for p in ps:
        if gcd(p, e) != 1: return False  # then p^f = t mod e with t a unit is impossible unless e=1
        x, ok = 1 % e, False
        for _ in range(e + 1):
            if x == t % e: ok = True; break
            x = x * p % e
        if not ok: return False
    return True

print("== Prop 7.4(a): (343,99,1) in Z7 x Z49")
plus = {0:[10,12,13,20,27,40,41,45],1:[3,12,17,26,27,41],2:[20,31,38,40,41,47],
        3:[3,7,13,14,19,20,21,24,26,33,42,47],4:[5,12,17,20,24,27,31,45],
        5:[5,7,13,17,21,28,35,38,40,41],6:[5,10,13,14,17,27,28,33,35,42]}
minus = {0:[5,6,7,14,17,28,34,48],1:[14,21,24,33,35,48],2:[17,21,26,28,34,42],3:[5,12,17,40,48],
         4:[3,6,7,10,35,38,40,42],5:[6,12,31],6:[34,45,47]}
D = {}
for i in plus:
    for j in plus[i]: D[(i, j)] = 1
    for j in minus[i]:
        assert (i, j) not in D; D[(i, j)] = -1
dims = (7, 49)
print(" params (v,k,s):", params(D, dims), " DD^-1 = 98+G:", auto_ok(D, dims, 98, 1))
b = [sum(D.get((i, j), 0) for i in range(7)) for j in range(49)]
exp = [1 if j % 7 in (3, 5) else -3 if j in (6, 34, 48) else 4 if j in (13, 20, 27, 41) else 0 for j in range(49)]
print(" contraction b as printed:", b == exp)
print(" support classes of b mod 7:", sorted({j % 7 for j in range(49) if b[j]}),
      " of b^(2):", sorted({(2 * j) % 7 for j in range(49) if b[j]}))
print(" classes of coefficients not in {0,1}: b:", sorted({j % 7 for j in range(49) if b[j] not in (0, 1)}),
      " b^(2):", sorted({(2 * j) % 7 for j in range(49) if b[j] not in (0, 1)}))
print(" 2 multiplier up to sign (brute force):", is_mult(D, dims, 2))
print(" all multipliers up to sign t (units mod lcm 49):", [t for t in range(1, 49) if t % 7 and is_mult(D, dims, t)])

print("== Prop 7.4(b): (91,36,0) in Z7 x Z13")
A = {(1,):1, (2,):1, (4,):1, (0,):-1}
B = {(j,):1 for j in (0,1,3,4,5,10)}; B.update({(j,):-1 for j in (2,7,9)})
print(" AA^-1=4:", auto_ok(A, (7,), 4, 0), " BB^-1=9:", auto_ok(B, (13,), 9, 0))
D = {(i, j): A.get((i,), 0) * B.get((j,), 0) for i in range(7) for j in range(13)}
D = {x: c for x, c in D.items() if c}
print(" params:", params(D, (7, 13)), " DD^-1=36:", auto_ok(D, (7, 13), 36, 0))
print(" contraction to Z7 == 3A:", all(sum(D.get((i, j), 0) for j in range(13)) == 3 * A.get((i,), 0) for i in range(7)),
      " to Z13 == 2B:", all(sum(D.get((i, j), 0) for i in range(7)) == 2 * B.get((j,), 0) for j in range(13)))
print(" 2 mult up to sign of D:", is_mult(D, (7, 13), 2), " 3:", is_mult(D, (7, 13), 3))
print(" zeros of A:", sorted(i for i in range(7) if (i,) not in A), " zeros of A^(3):", sorted(i for i in range(7) if (i,) not in mult(A, (7,), 3)))
print(" zeros of B:", sorted(j for j in range(13) if (j,) not in B), " zeros of B^(2):", sorted(j for j in range(13) if (j,) not in mult(B, (13,), 2)))
print(" A^(2)==A:", mult(A, (7,), 2) == A, " B^(3)==[12]B:", mult(B, (13,), 3) == shift(B, (13,), (12,)))
print(" 2 mult of A:", is_mult(A, (7,), 2), "3 of A:", is_mult(A, (7,), 3), "2 of B:", is_mult(B, (13,), 2), "3 of B:", is_mult(B, (13,), 3))
print(" all t (unit mod 91) mult up to sign of D:", [t for t in range(1, 91) if gcd(t, 91) == 1 and is_mult(D, (7, 13), t)])

def orb(u, x, v):
    o, y = set(), x % v
    while y not in o: o.add(y); y = y * u % v
    return o

def orbset(v, u, P, N):
    D = {}
    for x in P:
        for y in orb(u, x, v):
            assert D.get((y,), 1) == 1; D[(y,)] = 1
    for x in N:
        for y in orb(u, x, v):
            assert (y,) not in D or D[(y,)] == -1, "overlap"; D[(y,)] = -1
    return D

print("== Prop 7.5: (285,213,17) in Z285")
D = orbset(285, 17, [0,1,6,10,13,15,95,133], [5,7,19,30,57])
print(" params:", params(D, (285,)), " DD^-1=196+17G:", auto_ok(D, (285,), 196, 17))
print(" D(1),D(7),D(2):", D.get((1,),0), D.get((7,),0), D.get((2,),0))
print(" 7 mult up to sign:", is_mult(D, (285,), 7), " 2:", is_mult(D, (285,), 2))
print(" 7 in M(49,285):", inM(7, 49, 285), " 2 in M(196,285):", inM(2, 196, 285), " 7 in M(196,285):", inM(7, 196, 285))
print(" M(196,285) units:", [t for t in range(1, 285) if gcd(t, 285) == 1 and inM(t, 196, 285)])
print(" v-2s+lam:", 285 - 2 * 71 + 17, " gcd(16,285):", gcd(16, 285))
print(" all mult up to sign:", [t for t in range(1, 285) if gcd(t, 285) == 1 and is_mult(D, (285,), t)])

print("== Prop 7.6: (217,112,12) in Z217")
D = orbset(217, 38, [0,6,12,21,31], [3])
print(" params:", params(D, (217,)), " DD^-1=100+12G:", auto_ok(D, (217,), 100, 12))
print(" 38^5 mod 217:", pow(38, 5, 217), " D^(5)==D:", mult(D, (217,), 5) == D)
print(" 2 mult up to sign:", is_mult(D, (217,), 2), " D(3),D(6):", D.get((3,),0), D.get((6,),0), " gcd(4,217):", gcd(4, 217))
print(" 2,5 in M(100,217):", inM(2, 100, 217), inM(5, 100, 217))
print(" all mult up to sign:", [t for t in range(1, 217) if gcd(t, 217) == 1 and is_mult(D, (217,), t)])

print("== Prop 7.7(a): (36,11,2) in Z6 x Z6")
D = {}
def add(D, x, c): D[x] = D.get(x, 0) + c
for i in range(6): add(D, (i % 6, (5 * i) % 6), 1)
for j in range(6): add(D, (5, j), 1)
add(D, (5, 1), -3)
D = {x: c for x, c in D.items() if c}
print(" coefficients:", sorted(set(D.values())), " params:", params(D, (6, 6)), " DD^-1=9+2G:", auto_ok(D, (6, 6), 9, 2))
print(" D^(-1)==[(2,4)]D:", mult(D, (6, 6), -1) == shift(D, (6, 6), (2, 4)), " -1 mult:", is_mult(D, (6, 6), -1))
print("== Prop 7.7(b): (64,22,6) in Z2^2 x Z4^2")
dims = (2, 2, 4, 4); D = {}
gens = [((0,0,0,1), (0,1,0,0)), ((0,0,1,0), (1,0,0,0)), ((0,0,1,1), (1,1,0,0))]
for g, w in gens:
    for i in range(4):
        x = tuple((i * a) % d for a, d in zip(g, dims))
        add(D, x, 1); add(D, tuple((a + b) % d for a, b, d in zip(x, w, dims)), 1)
add(D, (0,0,0,0), -4)
D = {x: c for x, c in D.items() if c}
print(" coefficients:", sorted(set(D.values())), " params:", params(D, dims), " DD^-1=16+6G:", auto_ok(D, dims, 16, 6))
print(" D^(-1)==D:", mult(D, dims, -1) == D, " #2-torsion:", sum(1 for x in product(*[range(d) for d in dims]) if all((2*a) % d == 0 for a, d in zip(x, dims))))

print("== Example 7.17: (475,238,117) in Z475")
v, k, lam = 475, 238, 117; n = k - lam
import math
s2 = n + lam * v; s = math.isqrt(s2); print(" n:", n, " s^2:", s2, " s:", s, s * s == s2, " gcd(v,n):", gcd(v, n))
T = [t for t in range(1, v) if gcd(t, v) == 1 and inM(t, n, v)]
print(" |T|:", len(T), " T mod 5:", sorted({t % 5 for t in T}), " T == powers of 11:", sorted(T) == sorted(orb(11, 1, v)))
for p0 in (95,):
    F = [x for x in range(v) if all((t * x - x - p0) % v for t in T)]
    print(" p0=95: F =", len(F), " free == multiples of 5:", F == list(range(0, v, 5)), " F+3(k-|s|):", len(F) + 3 * (k - s), " 4F:", 4 * len(F), " 2n:", 2 * n)
best = min((len([x for x in range(v) if all((t * x - x - p0) % v for t in T)]), p0) for p0 in range(1, v))
print(" min F over p0:", best)
