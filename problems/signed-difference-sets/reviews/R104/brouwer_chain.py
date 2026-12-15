# Brouwer 1985 subfield construction as amorphic scheme (Davis-Xiang math/0409401 Thm 4.1):
# V = F_{q1}^{2l}, n = q1^l = 2^m, chain F_2 <= F_{q_d} < ... < F_{q_1}, Q elliptic.
# Classes (r-values of NL type): n/q1 - 1, n/q_i - n/q_{i-1} (i >= 2), n - n/q_d.
# Any union of classes is NL_n(sum r). Do the sums hit n/2 + 1 or n/2 - 2?
from itertools import combinations
def chains(e1):  # strictly decreasing divisor chains starting at e1
    out = [[e1]]
    for e in range(1, e1):
        if e1 % e == 0:
            out += [[e1] + c for c in chains(e)]
    return out
for m in range(3, 13):
    n = 2**m; hits = set()
    for e1 in [e for e in range(1, m + 1) if m % e == 0]:
        for ch in chains(e1):
            q = [2**e for e in ch]
            rs = [n // q[0] - 1] + [n // q[i] - n // q[i-1] for i in range(1, len(q))] + [n - n // q[-1]]
            sums = {0}
            for x in rs: sums |= {s + x for s in sums}
            for t in (n//2 + 1, n//2 - 2):
                if t in sums: hits.add((t, tuple(ch)))
    print(m, n, sorted(hits) if hits else "no union hits n/2+1 or n/2-2")
