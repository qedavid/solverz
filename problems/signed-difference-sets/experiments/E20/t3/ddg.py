"""G23: the 2 open DDG tuples (32,15,6,7,4,8), (32,17,8,9,4,8) (m = 4 classes of size n = 8). Cayley over an abelian G
with classes the cosets of N (|N| = 8) is a DDS: DD* = k + l1 (N - 1) + l2 (G - N). Fold over an involution u in N
with G = <u> x H (u of height 0, i.e. u not in 2G): X = D0 - D1 in Z[H] is ternary with XX* = k - l1 = 9, an
SDS(H, 9, 0) with |H| = 16. Lists which (G, N) the fold covers; t1 has every SDS(16, 9, 0) killed by our rules."""
import itertools

GROUPS = [[32], [2, 16], [4, 8], [2, 2, 8], [2, 4, 4], [2, 2, 2, 4], [2, 2, 2, 2, 2]]
TUPLES = [(32, 15, 6, 7, 4, 8), (32, 17, 8, 9, 4, 8)]


def run():
    for v, k, l1, l2, m, n in TUPLES:
        assert k * k == k + l1 * (n - 1) + l2 * (v - n), "class size n"
        assert k - l1 == 9
    for ms in GROUPS:
        els = list(itertools.product(*[range(d) for d in ms]))
        add = lambda a, b: tuple((x + y) % d for x, y, d in zip(a, b, ms))  # noqa: E731
        zero = tuple(0 for _ in ms)
        twoG = {add(x, x) for x in els}
        split = {x for x in els if x != zero and add(x, x) == zero and x not in twoG}
        subs = set()
        for gens in itertools.combinations_with_replacement(els, 3):
            S = {zero}
            frontier = [zero]
            while frontier:
                a = frontier.pop()
                for g in gens:
                    b = add(a, g)
                    if b not in S:
                        S.add(b)
                        frontier.append(b)
                if len(S) > 8:
                    break
            if len(S) == 8:
                subs.add(frozenset(S))
        cov = sum(1 for N in subs if N & split)
        print(f"G={ms}: subgroups of order 8: {len(subs)}, covered by the fold: {cov}")


run()
