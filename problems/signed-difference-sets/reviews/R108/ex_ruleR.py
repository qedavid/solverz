# Independent checks of Example ex:ruleR: (69,64,25) on Z_69 = Z_3 x Z_23.
import itertools, math
v, k, lam = 69, 64, 25
n = k - lam; s2 = k + lam*(v-1)
print("n =", n, "s^2 =", s2, "s =", math.isqrt(s2), math.isqrt(s2)**2 == s2, "gcd(v,n) =", math.gcd(v, n))
print("4 = 3^3 mod 23:", pow(3, 3, 23) == 4, " 4 = 13^5 mod 69:", pow(13, 5, 69) == 4, " gcd(42,23) =", math.gcd(42, 23))
QR = sorted({(x*x) % 23 for x in range(1, 23)}); NQR = [x for x in range(1, 23) if x not in QR]
orb4 = set()
for y in range(23):
    o = frozenset((y * pow(4, e, 23)) % 23 for e in range(22)); orb4.add(o)
print("orbits of y->4y:", sorted(len(o) for o in orb4), set(QR) in orb4, set(NQR) in orb4)
# slices constant on orbits, values in {0,+-1}; rule W: |z|<=kappa, kappa=z mod 2, 23*kappa = z^2 mod 3
ok = set()
for c0, c1, c2 in itertools.product((-1, 0, 1), repeat=3):
    kap = abs(c0) + 11*abs(c1) + 11*abs(c2); z = c0 + 11*c1 + 11*c2
    if abs(z) <= kap and (kap - z) % 2 == 0 and (23*kap - z*z) % 3 == 0: ok.add(kap)
print("admissible kappa:", sorted(ok))
sums = sorted({a+b+c for a in ok for b in ok for c in ok}, reverse=True)
print("three-slice sums:", sums[:6], " 64 reachable:", 64 in sums)
# Rule T (prop:ruleT) at p=3, r=23, t=25, q=1, B=2, M=39: brute force over y(1,.), y(2,.) constant on t-orbits
p, r, t, B, M = 3, 23, 25, 2, 39
print("t=25: 1 mod 3", t % 3 == 1, "!=1 mod 23", t % 23 != 1, "3^7=25 mod 23", pow(3, 7, 23) == t % 23, "13^8=25 mod 69", pow(13, 8, 69) == t)
orbT = {}
for w in range(r):
    orbT[w] = min((w * pow(t, e, r)) % r for e in range(r))
reps = sorted(set(orbT.values()))
sols = 0
for vals in itertools.product(range(-B, B+1), repeat=2*len(reps)):
    y = [[0]*r] + [[vals[(i-1)*len(reps) + reps.index(orbT[w])] for w in range(r)] for i in (1, 2)]
    if any(abs(y[i][w] - y[j][w]) > B for w in range(r) for i in range(3) for j in range(3)): continue
    if sum(p*sum(y[i][w]**2 for i in range(3)) - sum(y[i][w] for i in range(3))**2 for w in range(r)) != (p-1)*M: continue
    good = True
    for g in range(r):
        for h in (1, 2):
            val = sum(y[i][w]*(y[i][(w+g) % r] - y[(i+h) % 3][(w+g) % r]) for w in range(r) for i in range(3))
            if val != (M if g == 0 else 0): good = False; break
        if not good: break
    if good: sols += 1
print("rule T solutions y:", sols, "(0 means rule T alone excludes the case)")
