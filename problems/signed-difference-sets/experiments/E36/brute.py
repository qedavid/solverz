"""Independent control for x_dds_search: count D ∋ 0, |D| = k, with D D^(-1) = k + l1 (N - 1) + l2 (G - N)
by listing every k-subset containing 0 and counting differences directly, for every subgroup N of the given order
(found as every subset closed under addition, via generated subgroups of up to 3 generators).
python brute.py m1,m2,... order k l1 l2  -> one line per N, sorted like x_dds_search (count only)."""
import itertools, sys

ms = tuple(int(x) for x in sys.argv[1].split(","))
order, k, l1, l2 = (int(x) for x in sys.argv[2:6])
els = list(itertools.product(*[range(m) for m in ms]))
zero = els[0]
add = lambda a, b: tuple((x + y) % m for x, y, m in zip(a, b, ms))  # noqa: E731
sub = lambda a, b: tuple((x - y) % m for x, y, m in zip(a, b, ms))  # noqa: E731

subs = []
for gens in itertools.combinations_with_replacement(els, 3):
    S = {zero}; fr = [zero]
    while fr:
        a = fr.pop()
        for g in gens:
            b = add(a, g)
            if b not in S: S.add(b); fr.append(b)
    if len(S) == order and S not in subs:
        subs.append(S)
rest = els[1:]
for N in subs:
    cnt = 0
    for c in itertools.combinations(rest, k - 1):
        D = (zero,) + c
        d = {}
        for a in D:
            for b in D:
                if a != b:
                    g = sub(a, b); d[g] = d.get(g, 0) + 1
        if all(d.get(g, 0) == (l1 if g in N else l2) for g in rest):
            cnt += 1
    print(ms, sorted(N), cnt, flush=True)
