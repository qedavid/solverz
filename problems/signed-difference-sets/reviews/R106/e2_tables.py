"""F4: LSZ (L267) open table cases, abelian (mn, n, mn, m) RDS (u = mn = |G/N|, |N| = n): which does E2 settle
(prime p || u, p^2 > 2u, N not a p-group) and which the version without p^2 > 2u (F3)?"""
OPEN = {2: [24, 96, 98], 3: [12, 13, 39, 48], 4: [12, 20, 48, 49, 80, 98]}  # L267 Tables 1-3, entries marked "?"

def factor(x):
    f, d = {}, 2
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1; x //= d
        d += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f

e2 = strong = 0
for m, ns in OPEN.items():
    for n in ns:
        u = m * n; fu = factor(u); fn = factor(n)
        ps = [p for p, e in fu.items() if e == 1 and not (len(fn) == 1 and p in fn)]
        by_e2 = [p for p in ps if p * p > 2 * u]
        e2 += bool(by_e2); strong += bool(ps)
        print(f"({u},{n},{u},{m}): primes p || u with N not a p-group: {ps}; with p^2 > 2u: {by_e2}")
print(f"open cases: {sum(map(len, OPEN.values()))}; settled by E2 as stated: {e2}; without the size condition: {strong}")
