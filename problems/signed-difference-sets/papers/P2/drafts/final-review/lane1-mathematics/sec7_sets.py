"""Recompute every printed set and numerical claim of Section 7 (Multipliers)."""
from sds import *
from math import gcd

def mult(D, t, mods):
    return {tuple((t * a) % m for a, m in zip(x, mods)): c for x, c in D.items()}

def is_mult_up_to_sign(D, t, mods):
    Dt = mult(D, t, mods)
    for g in elements(mods):
        T = {add(x, g, mods): c for x, c in D.items()}
        if T == Dt: return '+'
        if {x: -c for x, c in T.items()} == Dt: return '-'
    return None

def orbit(u, x, v):
    o = set(); y = x
    while y not in o: o.add(y); y = (y * u) % v
    return o

# Prop 7.x (a): (343,99,1) in Z7 x Z49, Table 2
rows = {0: ([10,12,13,20,27,40,41,45],[5,6,7,14,17,28,34,48]),
        1: ([3,12,17,26,27,41],[14,21,24,33,35,48]),
        2: ([20,31,38,40,41,47],[17,21,26,28,34,42]),
        3: ([3,7,13,14,19,20,21,24,26,33,42,47],[5,12,17,40,48]),
        4: ([5,12,17,20,24,27,31,45],[3,6,7,10,35,38,40,42]),
        5: ([5,7,13,17,21,28,35,38,40,41],[6,12,31]),
        6: ([5,10,13,14,17,27,28,33,35,42],[34,45,47])}
mods = (7, 49); D = {}
for i, (P, N) in rows.items():
    for j in P: D[(i, j)] = 1
    for j in N: D[(i, j)] = -1
print('FMT (a): params', sds_params(D, mods), 's', sum(D.values()), 'n', 99 - 1)
b = {}
for (i, j), c in D.items(): b[j] = b.get(j, 0) + c
bb = {j: c for j, c in b.items() if c}
pred = {j: (1 if j % 7 in (3, 5) else -3 if j in (6, 34, 48) else 4 if j in (13, 20, 27, 41) else 0) for j in range(49)}
print('  contraction b as printed:', all(b.get(j, 0) == pred[j] for j in range(49)))
print('  2 multiplier up to sign?', is_mult_up_to_sign(D, 2, mods), ' gcd(v,n)', gcd(343, 98))
# (b) CW(91,36)
A = {(1,): 1, (2,): 1, (4,): 1, (0,): -1}
B = {(j,): 1 for j in (0, 1, 3, 4, 5, 10)}; B.update({(j,): -1 for j in (2, 7, 9)})
print('FMT (b): A', sds_params(A, (7,)), 'B', sds_params(B, (13,)))
D2 = {(i, j): a * bv for (i,), a in A.items() for (j,), bv in B.items()}
print('  D params', sds_params(D2, (7, 13)), '2:', is_mult_up_to_sign(D2, 2, (7, 13)), '3:', is_mult_up_to_sign(D2, 3, (7, 13)))
print('  zeros of A', sorted(x for x in range(7) if (x,) not in A), 'zeros of A^(3)', sorted(x for x in range(7) if (x,) not in mult(A, 3, (7,))))
print('  zeros of B', sorted(x for x in range(13) if (x,) not in B), 'zeros of B^(2)', sorted(x for x in range(13) if (x,) not in mult(B, 2, (13,))))
print('  A^(2)==A', mult(A, 2, (7,)) == A, ' B^(3)==[12]B', mult(B, 3, (13,)) == {((j + 12) % 13,): c for (j,), c in B.items()})
# Johnson's G - 2E
E = {0, 1, 4, 6}; J = {(x,): (-1 if x in E else 1) for x in range(13)}
print("Johnson G-2E:", sds_params(J, (13,)), '2:', is_mult_up_to_sign(J, 2, (13,)), 's', sum(J.values()))
# Prop SMT: Z285
v = 285
P = set().union(*[orbit(17, x, v) for x in (0, 1, 6, 10, 13, 15, 95, 133)])
N = set().union(*[orbit(17, x, v) for x in (5, 7, 19, 30, 57)])
print('SMT: P,N disjoint', not (P & N))
D3 = {(x,): 1 for x in P}; D3.update({(x,): -1 for x in N})
print('  params', sds_params(D3, (v,)), 's', sum(D3.values()), '7:', is_mult_up_to_sign(D3, 7, (v,)), '2:', is_mult_up_to_sign(D3, 2, (v,)), '17:', is_mult_up_to_sign(D3, 17, (v,)))
print('  D(1),D(7),D(2)', D3.get((1,), 0), D3.get((7,), 0), D3.get((2,), 0), ' v-2s+lambda', 285 - 2 * sum(D3.values()) + 17)
# Prop multiplier conjecture: Z217
v = 217
P = set().union(*[orbit(38, x, v) for x in (0, 6, 12, 21, 31)]); N = orbit(38, 3, v)
D4 = {(x,): 1 for x in P}; D4.update({(x,): -1 for x in N})
print('MultConj: disjoint', not (P & N), 'params', sds_params(D4, (v,)), 's', sum(D4.values()), '5:', is_mult_up_to_sign(D4, 5, (v,)), '2:', is_mult_up_to_sign(D4, 2, (v,)), '38^5 mod 217', pow(38, 5, 217))
print('  D(3),D(6)', D4.get((3,), 0), D4.get((6,), 0))
def inM(t, n, e):
    ps = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
    return all(any(pow(p, f, e) == t % e for f in range(0, 2 * e)) for p in ps)
print('  2 in M(196,285)', inM(2, 196, 285), ' 7 in M(196,285)', inM(7, 196, 285), ' 7 in M(49,285)', inM(7, 49, 285),
      ' 2 in M(100,217)', inM(2, 100, 217), ' 5 in M(100,217)', inM(5, 100, 217), ' 2,3 in M(36,91)', inM(2, 36, 91), inM(3, 36, 91))
# Johnsen (a): Z6 x Z6
mods = (6, 6)
Asub = coset((1, 5), (0, 0), mods); Bset = {(5, j): 1 for j in range(6)}
D5 = lin((1, Asub), (1, Bset), (-3, {(5, 1): 1}))
print('Johnsen (a): params', sds_params(D5, mods), 's', sum(D5.values()), ' D^(-1) == [(2,4)]D',
      mult(D5, -1, mods) == {add(x, (2, 4), mods): c for x, c in D5.items()})
s1 = sum(1 for x in elements(mods) if add(x, x, mods) == (0, 0)); print('  2^{s1}', s1, ' k/lambda+1', 11 / 2 + 1)
# Johnsen (b): Z2^2 x Z4^2
mods = (2, 2, 4, 4)
L = [coset(g, (0, 0, 0, 0), mods) for g in [(0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1)]]
u1 = (1, 0, 0, 0); u2 = (0, 1, 0, 0); w = [u2, u1, add(u1, u2, mods)]
terms = []
for Li, wi in zip(L, w):
    terms.append((1, Li)); terms.append((1, {add(x, wi, mods): 1 for x in Li}))
D6 = lin(*terms, (-4, {(0, 0, 0, 0): 1}))
print('Johnsen (b): params', sds_params(D6, mods), 's', sum(D6.values()), ' D^(-1)==D', mult(D6, -1, mods) == D6,
      ' 2^{s1}', sum(1 for x in elements(mods) if add(x, x, mods) == (0, 0, 0, 0)))
# Example forced (475,238,117)
v = 475; n = 121
T = sorted({pow(11, f, v) for f in range(1, 1000)})
T = [t for t in T if gcd(t, v) == 1]
free = [x for x in range(v) if all((t * x - x - 95) % v for t in T)]
print('forced: |T|', len(T), 'all T = 1 mod 5', all(t % 5 == 1 for t in T), 'F', len(free), 'free = multiples of 5', free == list(range(0, v, 5)))
s = 236; print('  s^2', 238 + 117 * 474, s * s, ' F+3(k-|s|)', len(free) + 3 * (238 - s), '2n', 2 * n, '2F', 2 * len(free))
