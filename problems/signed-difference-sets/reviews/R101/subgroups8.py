"""Control for pds_e4c4_split.py: order-8 subgroups of C2^4 x C4 (-> (64,7,6,0) PDS count) and pairs meeting trivially
(-> PCP(2) (64,14,6,2) PDS count)."""
import itertools
ns = (2, 2, 2, 2, 4)
els = list(itertools.product(*[range(n) for n in ns]))
add = lambda a, b: tuple((x + y) % n for x, y, n in zip(a, b, ns))
def span(gens):
    S = {tuple(0 for _ in ns)}
    while True:
        T = S | {add(a, g) for a in S for g in gens}
        if T == S: return frozenset(S)
        S = T
subs = set()
for a, b, c in itertools.combinations_with_replacement(els, 3):
    H = span([a, b, c])
    if len(H) == 8: subs.add(H)
subs = list(subs)
pairs = sum(1 for H1, H2 in itertools.combinations(subs, 2) if len(H1 & H2) == 1)
print("order-8 subgroups", len(subs), "; pairs meeting trivially", pairs)
