"""Validation: engine verdict vs brute force over Y on H (C3, F1, box, M) from the definitions, s > 0."""
import lowprio, sys, math, itertools, time
import numpy as np
import engine as eng


def brute_exists(P, cap=2_000_000):
    H, p, b, c, s, k, lam, n = P["H"], P["p"], P["b"], P["c"], P["s"], P["k"], P["lam"], P["n"]
    N = H.N
    u = H.idx[(P["r"],) + tuple(0 for _ in P["kshape"])]
    # order: elements so that h - u is assigned before h when possible: plain index order, check F1 when both set
    pred = [H.idx[tuple((a - (P["r"] if i == 0 else 0)) % m for i, (a, m) in enumerate(zip(H.elems[h], H.shape)))] for h in range(N)]
    Q0 = lam * c + n
    Y = [0] * N
    cnt = [0]
    pb = p ** b

    def feas(rem, R, Q):
        if rem == 0:
            return R == 0 and Q == 0
        return abs(R) <= rem * c and 0 <= Q <= rem * c * c and R * R <= rem * Q

    def go(i, R, Q):
        cnt[0] += 1
        if cnt[0] > cap:
            raise RuntimeError("cap")
        if i == N:
            Ya = np.array(Y, dtype=np.int64)
            return eng.c3_ok(P, Ya) and eng.m_ok(P, Ya)
        for x in range(-c, c + 1):
            j = pred[i]
            if j < i and (x - Y[j]) % pb:
                continue
            nx = [h for h in range(N) if pred[h] == i and h < i]
            if any((Y[h] - x) % pb for h in nx):
                continue
            if feas(N - i - 1, R - x, Q - x * x):
                Y[i] = x
                if go(i + 1, R - x, Q - x * x):
                    return True
        Y[i] = 0
        return False

    if not feas(N, s, Q0):
        return False
    return go(0, s, Q0)


def main():
    shapes = [(2, 1, ()), (2, 2, ()), (2, 1, (3,)), (3, 1, ()), (3, 1, (2,)), (3, 2, ()), (3, 1, (4,)),
              (5, 1, ()), (2, 3, ()), (3, 1, (2, 2)), (2, 2, (3,)), (5, 1, (2,)), (7, 1, ())]
    agree = dis = skipped = 0
    tally = {}
    t0 = time.time()
    for p, j, ks in shapes:
        Hn = p ** j * (int(np.prod(ks)) if ks else 1)
        for c in range(1, 5):
            v = Hn * c
            for k in range(1, v + 1):
                for lam in range(-k, k + 1):
                    n = k - lam
                    if n <= 0 or n % (p * p):
                        continue
                    s2 = k + lam * (v - 1)
                    if s2 < 0 or math.isqrt(s2) ** 2 != s2:
                        continue
                    if lam * (v - 1) != s2 - k:
                        continue
                    bmax = 0
                    while n % p ** (2 * (bmax + 1)) == 0:
                        bmax += 1
                    for b in range(1, bmax + 1):
                        P = eng.setup(v, k, lam, p, j, ks, b)
                        try:
                            ex = brute_exists(P)
                        except RuntimeError:
                            skipped += 1
                            continue
                        try:
                            info = eng.decide(v, k, lam, p, j, ks, b, root_cap=5_000_000)[0]
                        except RuntimeError:
                            skipped += 1
                            continue
                        found = info["verdict"] == "FOUND"
                        if info.get("e1_exact_fail") or info.get("c3fail"):
                            print("INTERNAL", p, j, ks, v, k, lam, b, info, flush=True)
                        tally[(ex, info["verdict"], P["j"] == 1 and P["c"] < p ** b, P["np_"] > 1)] = tally.get((ex, info["verdict"], P["j"] == 1 and P["c"] < p ** b, P["np_"] > 1), 0) + 1
                        if found == ex:
                            agree += 1
                        else:
                            dis += 1
                            print("DISAGREE", p, j, ks, (v, k, lam), b, "brute", ex, info, flush=True)
    for kk in sorted(tally, key=str): print("tally exists,verdict,regime(j=1,c<p^b),nprime>1", kk, tally[kk])
    print("agree", agree, "disagree", dis, "skipped", skipped, "time", round(time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
