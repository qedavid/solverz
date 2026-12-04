"""Validation in the regime j = 1, c < p^b, nprime > 1, aimed at KILL verdicts that come after E exists.
Brute force independent of the E logic and of engine.roots: zeta by full enumeration of [-c,c]^K, then all columns
y in [-c,c]^p, entries congruent mod p^b, sum p zeta(kappa); all products; C3 on H by FFT; then (M)."""
import lowprio, sys, math, itertools, time
import numpy as np
import engine as eng


def brute(P, chunk=200000):
    p, b, c, s, n, lam, k = P["p"], P["b"], P["c"], P["s"], P["n"], P["lam"], P["k"]
    Hb, H = P["Hb"], P["H"]
    N = Hb.N
    if s % p:
        return False
    zetas = []
    for z in itertools.product(range(-c, c + 1), repeat=N):
        if p * sum(z) != s:
            continue
        C = Hb.corr(list(z))
        if p * p * C[0] == n + lam * p * c and all(p * p * C[g] == lam * p * c for g in range(1, N)):
            zetas.append(z)
    hidx = eng.coset_index(P)
    cols_by_sum = {}
    for r in range(p ** b):
        vals = [x for x in range(-c, c + 1) if (x - r) % p ** b == 0]
        for y in itertools.product(vals, repeat=p):
            cols_by_sum.setdefault(sum(y), set()).add(y)
    shapeH = H.shape
    for z in zetas:
        lists = [np.array(sorted(cols_by_sum.get(p * zk, [])), dtype=np.int64) for zk in z]
        if any(len(L) == 0 for L in lists):
            continue
        sizes = [len(L) for L in lists]
        total = int(np.prod(sizes))
        for start in range(0, total, chunk):
            ids = np.arange(start, min(total, start + chunk))
            Y = np.zeros((len(ids), H.N), dtype=np.int64)
            rem = ids.copy()
            for kk in range(N - 1, -1, -1):
                sel = rem % sizes[kk]
                rem //= sizes[kk]
                Y[:, hidx[kk]] = lists[kk][sel]
            F = np.fft.fftn(Y.reshape((len(ids),) + shapeH), axes=tuple(range(1, len(shapeH) + 1)))
            C = np.rint(np.fft.ifftn(np.abs(F) ** 2, axes=tuple(range(1, len(shapeH) + 1))).real).reshape(len(ids), H.N)
            ok = (C[:, 0] == lam * c + n) & np.all(C[:, 1:] == lam * c, axis=1)
            for i in np.nonzero(ok)[0]:
                if eng.c3_ok(P, Y[i]) and eng.m_ok(P, Y[i]):
                    return True
    return False



def main():
    shapes = [(3, (2,), 1), (3, (4,), 1), (3, (2, 2), 1), (3, (5,), 1), (5, (2,), 1), (5, (3,), 1), (5, (4,), 1),
              (2, (3,), 2), (2, (5,), 2), (7, (2,), 1), (2, (3, 3), 2)]
    tally = {}
    t0 = time.time()
    for p, ks, b in shapes:
        Kn = int(np.prod(ks))
        for c in range(1, p ** b):
            v = p * Kn * c
            for k in range(1, v + 1):
                for lam in range(-k, k + 1):
                    n = k - lam
                    if n <= 0 or n % p ** (2 * b) or n // p ** (2 * b) < 2:
                        continue
                    s2 = k + lam * (v - 1)
                    if s2 < 0 or math.isqrt(s2) ** 2 != s2:
                        continue
                    P = eng.setup(v, k, lam, p, 1, ks, b)
                    if (2 * c + 1) ** Kn > 3_000_000:
                        continue
                    info = eng.decide(v, k, lam, p, 1, ks, b)[0]
                    ex = brute(P)
                    key = (ex, info["verdict"])
                    tally[key] = tally.get(key, 0) + 1
                    print(p, ks, (v, k, lam), "b", b, "c", c, "nprime", P["np_"], "brute", ex, info["verdict"],
                          "esols", info["esols"], "roots", info.get("roots"), "boxok", info.get("boxok"),
                          "mok", info.get("mok"), flush=True)
                    if (info["verdict"] == "FOUND") != ex:
                        print("PROBLEM", info, flush=True)
    print(tally, "time", round(time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
