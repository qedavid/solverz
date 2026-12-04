"""Exhaustive index-3 building sets on N (|N| = 81) by decomposition: a building set is three INDEPENDENT pieces
whose owned class sets S_0, S_1, S_2 partition the nontrivial classes of N^ (each piece: values in {0,±1}, sum
sigma_t, |chi(A_t)| = 9 on S_t, 0 on the other nontrivial classes). Feasibility of (S, sigma) is invariant under
Aut(N^) (dual action), so it is decided once per orbit of class subsets (single-piece MILP, pmilp.py), then an
exact-cover pass looks for a partition.  usage: python decomp.py <N inv> <s0,s1,s2> <piece time limit> <tag>"""
import sys, time, json, itertools
import numpy as np
from grp import Ab
from fmilp import classes
from pmilp import solve_piece
from safepiece import safe_solve


def aut_perms(N):
    """all automorphisms of N (valid invertible matrices) as permutations of the character index set."""
    d = N.d
    ranges = []
    for i in range(d):
        for j in range(d):
            ni, nj = N.inv[i], N.inv[j]
            step = ni // np.gcd(ni, nj) if nj < ni else 1
            ranges.append([step * t for t in range(ni // step)])
    perms = []
    for ent in itertools.product(*ranges):
        M = np.array(ent, dtype=np.int64).reshape(d, d)
        img = ((N.coords @ M.T) % N.mods) @ N.radix
        if len(np.unique(img)) == N.v:
            perms.append(img)
    return np.array(perms)


REFINE = [int(t) for t in sys.argv[5].split(",")] if len(sys.argv) > 5 else [60, 300]
KEEP_UNKNOWN = len(sys.argv) > 6 and sys.argv[6] == "keep"


def main():
    inv = [int(t) for t in sys.argv[1].split(",")]
    sums = [int(t) for t in sys.argv[2].split(",")]
    tl = float(sys.argv[3]); tag = sys.argv[4]
    N = Ab(inv)
    cls = classes(N)
    C = len(cls)
    cls_of = np.full(N.v, -1)
    for ci, (a, o) in enumerate(cls):
        for u in range(1, o):
            if np.gcd(u, o) == 1:
                cls_of[N.index(N.coords[a] * u)] = ci
    phi = np.array([o - o // 3 for a, o in cls])
    t0 = time.time()
    P = aut_perms(N)
    cperm = np.array([[cls_of[p[a]] for a, o in cls] for p in P])  # |Aut| x C
    cperm = np.unique(cperm, axis=0)
    print(json.dumps(dict(N=inv, classes=C, aut=len(P), class_perms=len(cperm), secs=round(time.time() - t0, 1))),
          flush=True)
    nmask = 1 << C
    rep = np.full(nmask, -1, dtype=np.int64)
    bits = (1 << np.arange(C)).astype(np.int64)
    reps = []
    for m in range(nmask):
        if rep[m] >= 0:
            continue
        B = [i for i in range(C) if m >> i & 1]
        imgs = np.zeros(len(cperm), dtype=np.int64)
        for b in B:
            imgs |= bits[cperm[:, b]]
        rep[np.unique(imgs)] = m
        reps.append(m)
    print(json.dumps(dict(orbits=len(reps), secs=round(time.time() - t0, 1))), flush=True)
    # weights: k = sigma^2/81 + sum phi
    import os, pickle
    cache_path = f"logs/piececache_{'_'.join(map(str, inv))}_{'_'.join(map(str, sums))}.pkl"
    cache = pickle.load(open(cache_path, "rb")) if os.path.exists(cache_path) else {}
    feas = {}
    sol = {}
    nsolve = 0
    for sg in sorted(set(sums)):
        for m in reps:
            w = sg * sg // 81 + sum(int(phi[i]) for i in range(C) if m >> i & 1)
            if w > 81 or (sg * sg) % 81:
                feas[(m, sg)] = False
                continue
            own = [i for i in range(C) if m >> i & 1]
            if not own:
                # constant piece: sigma/81 * N must be in {0, ±1}
                feas[(m, sg)] = sg in (0, 81, -81)
                continue
            key = (m, sg)
            if key in cache and (cache[key] is not None or KEEP_UNKNOWN):
                feas[key] = cache[key]
                continue
            A, st = safe_solve(inv, own, sg, tl)
            nsolve += 1
            if nsolve % 50 == 0:
                pickle.dump(cache, open(cache_path, "wb"))
                print(json.dumps(dict(progress=nsolve, secs=round(time.time() - t0, 1))), flush=True)
            feas[(m, sg)] = A is not None if st not in (1, -1) else None  # None = unknown (time limit / crash)
            cache[(m, sg)] = feas[(m, sg)]
            if A is not None:
                sol[(m, sg)] = A
    pickle.dump(cache, open(cache_path, "wb"))
    unknown = sum(1 for v in feas.values() if v is None)
    nf = {sg: sum(1 for (m, s), v in feas.items() if s == sg and v) for sg in set(sums)}
    print(json.dumps(dict(piece_solves=nsolve, feasible_orbits=nf, unknown=unknown,
                          secs=round(time.time() - t0, 1))), flush=True)
    full = nmask - 1
    s0, s1, s2 = sums
    rr = np.array(reps)
    order_ = np.argsort(rr)
    pos_ = np.searchsorted(rr[order_], rep)
    repidx = rr[order_][pos_]  # orbit representative of every mask

    def cover():
        st = {}
        for sg in set(sums):
            vals = np.array([1 if feas[(m, sg)] else (2 if feas[(m, sg)] is None else 0) for m in reps], dtype=np.int8)
            st[sg] = vals[order_][pos_]
        good0 = np.nonzero(st[s0] > 0)[0]
        found_, count_, involved = None, 0, set()
        for m2 in [r for r in reps if st[s2][r] > 0]:
            cand = good0[(good0 & m2) == 0]
            m1 = (full ^ m2) ^ cand
            s1v = st[s1][m1]
            s0v = st[s0][cand]
            both = s1v > 0
            certain = both & (s1v == 1) & (s0v == 1) & (st[s2][m2] == 1)
            c = int(certain.sum())
            count_ += c
            if c and found_ is None:
                i = int(np.nonzero(certain)[0][0])
                found_ = (int(cand[i]), int(m1[i]), int(m2))
            for i in np.nonzero(both & ~certain)[0]:
                if st[s0][cand[i]] == 2:
                    involved.add((int(repidx[cand[i]]), s0))
                if st[s1][m1[i]] == 2:
                    involved.add((int(repidx[m1[i]]), s1))
                if st[s2][m2] == 2:
                    involved.add((int(m2), s2))
        return found_, count_, involved

    found, count, involved = cover()
    for tl2 in REFINE:
        if found or not involved:
            break
        print(json.dumps(dict(refine=len(involved), tl=tl2, which=sorted(involved), secs=round(time.time() - t0, 1))), flush=True)
        for (m, sg) in sorted(involved):
            own = [i for i in range(C) if m >> i & 1]
            A, stt = safe_solve(inv, own, sg, tl2)
            feas[(m, sg)] = (A is not None) if stt not in (1, -1) else None
            cache[(m, sg)] = feas[(m, sg)]
        pickle.dump(cache, open(cache_path, "wb"))
        found, count, involved = cover()
    print(json.dumps(dict(partitions_found=count, unknown_pieces_left=len(involved), first=found,
                          secs=round(time.time() - t0, 1))), flush=True)
    if found:
        pieces = []
        for m, sg in zip(found, sums):
            own = [i for i in range(C) if m >> i & 1]
            A, st = solve_piece(N, cls, own, sg, 600) if own else (np.full(N.v, sg // 81), 0)
            pieces.append(A)
        np.save(f"found/pieces_{tag}.npy", np.array(pieces))
        Z = np.exp(2j * np.pi * N.pairing() / N.E)
        F = np.array([Z @ p for p in pieces])
        own_ok = bool(np.all((np.abs(F[:, 1:]) > 1e-6).sum(0) == 1))
        print(json.dumps(dict(saved=f"found/pieces_{tag}.npy", owners_ok=own_ok,
                              sums=[int(p.sum()) for p in pieces])), flush=True)


if __name__ == "__main__":
    import multiprocessing
    multiprocessing.freeze_support()
    main()
