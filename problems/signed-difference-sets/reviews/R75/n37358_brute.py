# Third check, by hand-derived data: N37358 (369,192,44) on Z_369 = Z_9 x Z_41, t = 10 (fixes Z_9, order 5 on Z_41),
# M = <10> acts trivially on F = 41*Z_369 = Z_9, m = 5, s = 128. Brute force over {0,1,-1}^9.
import itertools, collections
k, lam, s, m = 192, 44, 128, 5
assert pow(10, 5, 41) == 1 and 10 % 9 == 1 and 148 + 44 * 369 == s * s
sol = 0; near = collections.Counter()
for a in itertools.product((0, 1, -1), repeat=9):
    w = sum(x * x for x in a); sm = sum(a)
    if (w - k) % m or ((sm - s) % m and (sm + s) % m): continue
    c = [sum(a[x] * a[(x + g) % 9] for x in range(9)) for g in range(1, 5)]
    near[tuple(sorted(c))] += 1
    if all((ci - lam) % m == 0 for ci in c): sol += 1
print('solutions', sol, 'distinct correlation profiles passing weight+sum', len(near))
