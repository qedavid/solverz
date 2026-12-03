"""Johnson's RoundSix.PQ.SignedSet (formal-round6/PQ.lean:14-17) and our IsSDS (Statement.lean), transcribed
literally, compared on every function G -> {-2,...,2} of small abelian groups (so the ternary clause is exercised).
Theirs: ternary; sum_x d(x)^2 = k; for t != 0, sum_x d(x+t) d(x) = lam.
Ours (on D = sign of a ternary d): #{x | D x != 0} = k; for g != 0, sum_x D(x) D(x+g) = lam.
Output: per group, the (k, lam) pairs realized by each, and the number of functions where they disagree."""
import itertools


def groups():
    yield "Z5", (5,)
    yield "Z2xZ2", (2, 2)
    yield "Z6", (6,)
    yield "Z3xZ3", (3, 3)


for name, mods in groups():
    G = list(itertools.product(*(range(m) for m in mods)))
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
    zero = tuple(0 for _ in mods)
    vals = (-2, -1, 0, 1, 2) if len(G) <= 6 else (-1, 0, 1)
    mism, theirs_set, ours_set = 0, set(), set()
    for f in itertools.product(vals, repeat=len(G)):
        d = dict(zip(G, f))
        # theirs: a predicate of (k, lam); collect every (k, lam) it holds for
        tern = all(v in (-1, 0, 1) for v in f)
        offs = {sum(d[add(x, t)] * d[x] for x in G) for t in G if t != zero}
        th = {(sum(v * v for v in f), offs.pop())} if tern and len(offs) == 1 else set()
        # ours: D : G -> SignType exists with D = d (only for ternary d, SignType has three values)
        offs2 = {sum(d[x] * d[add(x, g)] for x in G) for g in G if g != zero}
        ou = {(sum(1 for v in f if v != 0), offs2.pop())} if tern and len(offs2) == 1 else set()
        mism += th != ou
        theirs_set |= th
        ours_set |= ou
    print(name, "functions", len(vals) ** len(G), "mismatches", mism, "pairs equal", theirs_set == ours_set,
          sorted(p for p in ours_set if 1 <= p[0] < len(G)))
