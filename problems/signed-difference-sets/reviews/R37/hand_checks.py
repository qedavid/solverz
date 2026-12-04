"""Numeric checks of each hand step for CW(195, 100) on H = Z_65 (= Z_5 x Z_13 via CRT)."""
print('5^2 mod 13 =', pow(5, 2, 13), '(-1 = 12)')
print('2^6 mod 65 =', pow(2, 6, 65), '(-1 = 64)')
print('2 self-conj mod 195? any 2^i = -1 mod 195:', any(pow(2, i, 195) == 194 for i in range(1, 200)))
print('2 self-conj mod 15?', any(pow(2, i, 15) == 14 for i in range(1, 50)))
def cosets_closed(q, m):  # every q-cyclotomic coset mod m closed under negation
    seen, ok = set(), True
    for x in range(m):
        if x in seen: continue
        C, y = set(), x
        while y not in C: C.add(y); y = y * q % m
        seen |= C; ok &= all((-z) % m in C for z in C)
    return ok
print('2-cyclotomic cosets mod 65 closed under negation:', cosets_closed(2, 65))
print('5-cyclotomic cosets mod 13 closed under negation:', cosets_closed(5, 13))
# fibre sizes of Z_195 -> Z_65 and of the certificate map x -> (x mod 5, x mod 13)
from collections import Counter
print('fibres Z195->Z65:', set(Counter(x % 65 for x in range(195)).values()))
print('fibres Z195->Z5xZ13:', set(Counter((x % 5, x % 13) for x in range(195)).values()),
      'P = [[26],[40]] images:', (26 % 5, 26 % 13), (40 % 5, 40 % 13))
# Y(h) in [-3, 3], even => {-2, 0, 2}; differences along u (order 5) lie in [-4, 4]; divisible by 5 => 0
print('even values in [-3,3]:', [y for y in range(-3, 4) if y % 2 == 0],
      'nonzero multiples of 5 in [-4,4]:', [t for t in range(-4, 5) if t and t % 5 == 0])
# Y constant on P-cosets => Y = P*Z; a character nontrivial on P kills P, but |chi(Y)|^2 = 100
import cmath
z5 = cmath.exp(2j * cmath.pi / 5)
print('sum of 5th roots of unity:', abs(sum(z5 ** t for t in range(5))) < 1e-12)
