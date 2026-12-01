"""Transcribe both IsSDS definitions literally and compare them on every ternary f of small abelian groups."""
import itertools
def groups():
    yield "Z7", [(a,) for a in range(7)], (7,)
    yield "Z3xZ3", [(a, b) for a in range(3) for b in range(3)], (3, 3)
    yield "Z2xZ4", [(a, b) for a in range(2) for b in range(4)], (2, 4)
for name, G, mods in groups():
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
    zero = tuple(0 for _ in mods)
    idx = {g: i for i, g in enumerate(G)}
    shift = {t: [idx[add(x, t)] for x in G] for t in G}
    mism = 0; theirs_pairs = set(); ours_pairs = set()
    for f in itertools.product((-1, 0, 1), repeat=len(G)):
        corr = {t: sum(f[i] * f[shift[t][i]] for i in range(len(G))) for t in G}
        off = {corr[t] for t in G if t != zero}
        if len(off) != 1: continue
        lam = off.pop()
        # theirs: k := corr f 0 (any integer k with corr f t = if t = 0 then k else lam)
        theirs = (corr[zero], lam)
        # ours: k := #support (Nat), lam as above; D = sign(f)
        ours = (sum(1 for v in f if v != 0), lam)
        mism += theirs != ours
        theirs_pairs.add(theirs); ours_pairs.add(ours)
    print(name, "mismatches", mism, "pairs equal", theirs_pairs == ours_pairs, sorted(p for p in ours_pairs if 1 <= p[0] < len(G)))
