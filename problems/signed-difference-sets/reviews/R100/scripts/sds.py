"""Load objects, verify SDS, describe P, N. Read-only on WT."""
import itertools, sys
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/objects/"

def load(o):
    lines = open(WT + o + ".txt").read().split("\n")
    head = lines[0].split()
    mods = [int(x) for x in head[0].replace("C", " ").replace("x", " ").split()]
    D = {}
    for l in lines[1:]:
        t = l.split()
        if not t: continue
        D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
    return mods, D

def elems(mods):
    return list(itertools.product(*[range(m) for m in mods]))

def add(a, b, mods): return tuple((x + y) % m for x, y, m in zip(a, b, mods))
def neg(a, mods): return tuple((-x) % m for x, m in zip(a, mods))

def autocorr(mods, D):
    G = elems(mods); out = {}
    for g in G:
        out[g] = sum(D[x] * D.get(add(x, g, mods), 0) for x in D)
    return out

def is_sds(mods, D):
    ac = autocorr(mods, D); z = tuple(0 for _ in mods)
    vals = {ac[g] for g in ac if g != z}
    return len(vals) == 1, ac[z], vals

def is_pds(mods, S):
    """return (lambda,mu) multiset of difference counts on S and off S"""
    G = elems(mods); z = tuple(0 for _ in mods); Sset = set(S)
    cnt = {g: 0 for g in G}
    for a in S:
        for b in S:
            cnt[add(a, neg(b, mods), mods)] += 1
    on = {cnt[g] for g in G if g != z and g in Sset}
    off = {cnt[g] for g in G if g != z and g not in Sset}
    return on, off

if __name__ == "__main__":
    for o in sys.argv[1:]:
        mods, D = load(o)
        ok, k, lam = is_sds(mods, D)
        P = [x for x in D if D[x] == 1]; N = [x for x in D if D[x] == -1]
        print(o, mods, "SDS", ok, "k", k, "lam", lam, "|P|", len(P), "|N|", len(N), "N", N)
        print("  P diffs on/off", is_pds(mods, P), " N diffs", is_pds(mods, N) if len(N) > 1 else "-")
