"""E30 control, independent of pds_dfs.py: count regular (v, k, lam, mu) PDS that are unions of rational classes
{t g : t prime to exp G} of nonzero elements, by listing every union of total size k and counting differences directly
(no characters). A PDS with integer eigenvalues is such a union (sigma_t(chi(P)) = chi(P^(t))), so for (64, 21, 8, 6)
this counts all of them. python bf.py n1,n2,... k lam mu  -> one line: group, classes, unions tried, PDS count.
"""
import itertools
import math
import sys


def classes(ns):
    e = math.lcm(*ns)
    units = [t for t in range(1, e + 1) if math.gcd(t, e) == 1]
    seen, out = set(), []
    for g in itertools.product(*[range(n) for n in ns]):
        if g in seen or not any(g):
            continue
        c = {tuple(t * x % n for x, n in zip(g, ns)) for t in units}
        seen |= c
        out.append(sorted(c))
    return out


def is_pds(P, ns, lam, mu):
    S = set(P)
    cnt = {}
    for a in P:
        for b in P:
            if a != b:
                d = tuple((x - y) % n for x, y, n in zip(a, b, ns))
                cnt[d] = cnt.get(d, 0) + 1
    zero = tuple(0 for _ in ns)
    for g in itertools.product(*[range(n) for n in ns]):
        if g == zero:
            continue
        if cnt.get(g, 0) != (lam if g in S else mu):
            return False
    return True


def unions(cl, k):
    """Every set of classes with total size k (depth-first over the classes)."""
    sizes = [len(c) for c in cl]
    suf = [sum(sizes[i:]) for i in range(len(sizes) + 1)]

    def rec(i, left, chosen):
        if left == 0:
            yield list(chosen)
            return
        if i == len(cl) or suf[i] < left:
            return
        if sizes[i] <= left:
            chosen.append(i)
            yield from rec(i + 1, left - sizes[i], chosen)
            chosen.pop()
        yield from rec(i + 1, left, chosen)

    yield from rec(0, k, [])


def main():
    ns = tuple(int(x) for x in sys.argv[1].split(","))
    k, lam, mu = (int(x) for x in sys.argv[2:5])
    cl = classes(ns)
    tried = found = 0
    for u in unions(cl, k):
        tried += 1
        P = [g for i in u for g in cl[i]]
        if is_pds(P, ns, lam, mu):
            found += 1
    print(ns, (k, lam, mu), "classes", len(cl), "unions", tried, "PDS count", found, flush=True)


if __name__ == "__main__":
    main()
