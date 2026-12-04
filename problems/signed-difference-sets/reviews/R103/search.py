"""Exhaustive search of affine RDS (disjoint from N) and semiregular RDS (R cap N = {0}) in small
abelian groups, by transversals of the cosets of N; every hit is re-checked by the direct definition
and its signed combinations compared with C18/C30."""
import sys, time
from grp import Group, is_rds, sds_params, combo
from check_tests import check_affine, check_semi


def cosets(G, N):
    seen, reps = set(), []
    for g in G.elems:
        if g in seen:
            continue
        C = [G.add(g, x) for x in N]
        seen.update(C)
        reps.append(C)
    return reps


def transversals(G, N, lam, include_N, limit=None, tmax=None):
    """All R meeting each coset != N exactly once (and N in 0 if include_N), with every nonzero
    difference count <= lam."""
    cs = [C for C in cosets(G, N) if G.zero() not in C]
    out, cnt, chosen = [], {}, ([G.zero()] if include_N else [])
    t0 = time.time()

    def rec(i):
        if limit and len(out) >= limit or tmax and time.time() - t0 > tmax:
            return
        if i == len(cs):
            out.append(set(chosen))
            return
        # symmetry: none (translations by N would change R cap N only in the semiregular case)
        for e in cs[i]:
            added, ok = [], True
            for x in chosen:
                for d in (G.sub(e, x), G.sub(x, e)):
                    cnt[d] = cnt.get(d, 0) + 1
                    added.append(d)
                    if cnt[d] > lam:
                        ok = False
            if ok:
                chosen.append(e)
                rec(i + 1)
                chosen.pop()
            for d in added:
                cnt[d] -= 1
    rec(0)
    return out, (time.time() - t0)


def run_affine(mods, q, n, tmax=None):
    G = Group(mods)
    lam = (q - 1) // n
    tot, bad, nN = 0, 0, 0
    for N in G.subgroups(n):
        nN += 1
        Rs, t = transversals(G, set(N), lam, False, tmax=tmax)
        for R in Rs:
            tot += 1
            b, got = check_affine(G, R, set(N), q, n, lam, 'search', fft=True)
            if b:
                bad += 1
                print('MISMATCH', mods, sorted(N), sorted(R), b)
        print('  affine', mods, 'q=%d n=%d lam=%d' % (q, n, lam), 'N=%s' % sorted(N)[:4], 'RDS:', len(Rs),
              '(%.1fs%s)' % (t, ', TIMED OUT' if tmax and t > tmax else ''))
    return tot, bad


def run_semi(mods, n, limit=None, tmax=None, maxN=None):
    G = Group(mods)
    tot, bad = 0, 0
    import random
    Ns = sorted(G.subgroups(n), key=lambda S: sorted(S))
    if maxN and len(Ns) > maxN:
        Ns = random.Random(1).sample(Ns, maxN)
    for N in Ns:
        Rs, t = transversals(G, set(N), n, True, limit=limit, tmax=tmax)
        for R in Rs:
            tot += 1
            o = check_semi(G, R, set(N), n, fft=True)
            if not all(x[2] for x in o.values()):
                bad += 1
                print('MISMATCH', mods, sorted(N), sorted(R), o)
        print('  semiregular', mods, 'n=%d' % n, 'N=%s' % sorted(N)[:4], 'RDS:', len(Rs), '(%.1fs)' % t)
    return tot, bad


if __name__ == '__main__':
    which = sys.argv[1]
    T, B = 0, 0
    if which == 'affine':
        for mods, q, n in [([12], 5, 2), ([2, 6], 5, 2),
                           ([16], 7, 2), ([2, 8], 7, 2), ([4, 4], 7, 2), ([2, 2, 4], 7, 2), ([2, 2, 2, 2], 7, 2),
                           ([20], 9, 2), ([2, 10], 9, 2),
                           ([24], 11, 2), ([2, 12], 11, 2), ([2, 2, 6], 11, 2),
                           ([24], 5, 4), ([2, 12], 5, 4), ([2, 2, 6], 5, 4),
                           ([24], 7, 3), ([2, 12], 7, 3), ([2, 2, 6], 7, 3),
                           ([40], 9, 4), ([2, 20], 9, 4), ([2, 2, 10], 9, 4)]:
            t, b = run_affine(mods, q, n); T += t; B += b
    elif which == 'affine80':
        for mods in ([80], [2, 40], [4, 20], [2, 2, 20], [2, 2, 2, 10]):
            t, b = run_affine(mods, 9, 8, tmax=600); T += t; B += b
    elif which == 'semi':
        for mods, n in [([8], 2), ([2, 4], 2), ([2, 2, 2], 2), ([27], 3), ([3, 9], 3), ([3, 3, 3], 3)]:
            t, b = run_semi(mods, n); T += t; B += b
    elif which == 'semi64':
        for mods in ([64], [2, 32], [4, 16], [8, 8], [2, 2, 16], [2, 4, 8], [4, 4, 4], [2, 2, 2, 8],
                     [2, 2, 4, 4], [2, 2, 2, 2, 4], [2, 2, 2, 2, 2, 2]):
            t, b = run_semi(mods, 4, limit=10, tmax=20, maxN=6); T += t; B += b
    print(which, 'RDS checked:', T, 'mismatches:', B)
