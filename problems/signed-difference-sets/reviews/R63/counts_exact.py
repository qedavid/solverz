# H99 refuter: exact feasibility of the coset-type count system at level t of a Ma quotient (own code).
# Unknowns: the multiset of N1 = |H_{t+1}| cosets, each a multiset of p values y in [-c_t, c_t], pairwise = mod p^b,
# each = 0 mod p^min(t,b) (unless nodiv), coset sum Y1 = 0 mod p^min(t+1,b) (unless nodiv).
# Constraints: sum Y1 = s (s and -s tried), sum Y1^2 = k + lam(p c_t - 1), sum sum y^2 = k + lam(c_t - 1),
# sum sum|y| <= k with k - sum even, sum sum maxmark(y, c_t) >= k.  Exact: enumerate the Y1 multisets, then a DP over
# (W = sum of pattern weights, A) -> max M, where sum y^2 = Y1^2/p + p^(2b-1) W per coset (Lagrange).
# Usage: python counts_exact.py v k lam p j kshape t [nodiv]   -> FEASIBLE <witness> | INFEASIBLE
import sys, math
from fractions import Fraction
def vp(x, p):
    c = 0
    while x % p == 0: x //= p; c += 1
    return c
def main(v, k, lam, p, j, kshape, t, nodiv=False):
    ko = math.prod(kshape); n = k - lam; b = vp(n, p) // 2; pb = p ** b
    c = v // (p ** j * ko); assert c * p ** j * ko == v and ko % p
    ct = p ** t * c; N1 = p ** (j - t - 1) * ko
    d0 = 1 if nodiv else p ** min(t, b); d1 = 1 if nodiv else p ** min(t + 1, b)
    tot = k + lam * (v - 1); s = math.isqrt(tot); assert s * s == tot
    Q1 = k + lam * (p * ct - 1); Q0 = k + lam * (ct - 1)
    mm = lambda y: ct if (ct - y) % 2 == 0 else ct - 1
    vals = [y for y in range(-ct, ct + 1) if y % d0 == 0]
    opts = {}  # Y1 -> set of (W, A, M)
    def rec(cur, start):
        if len(cur) == p:
            Y1 = sum(cur)
            if Y1 % d1: return
            W = sum((cur[a] - cur[bb]) ** 2 for a in range(p) for bb in range(a + 1, p))
            assert W % (pb * pb) == 0
            opts.setdefault(Y1, set()).add((W // (pb * pb), sum(abs(y) for y in cur), sum(mm(y) for y in cur)))
            return
        for i in range(start, len(vals)):
            y = vals[i]
            if cur and (y - cur[0]) % pb: continue
            rec(cur + [y], i)
    rec([], 0)
    budget = (p * Q0 - Q1)
    if budget % (pb * pb): return "INFEASIBLE (budget not integral)", 0
    budget //= pb * pb
    assert budget == (p - 1) * (n // (pb * pb)), (budget, n)
    ws = sorted(opts)
    # per Y1 value: best M for each (W, A)
    best1 = {w: {} for w in ws}
    for w in ws:
        for (W, A, M) in opts[w]:
            if W <= budget and A <= k and best1[w].get((W, A), -1) < M: best1[w][(W, A)] = M
    nmult = 0
    for sg in ([s, -s] if s else [s]):
        # enumerate multisets of N1 values from ws with sum sg and square sum Q1
        stack = []
        def go(i, cnt, sm, sq, chosen):
            nonlocal nmult
            if cnt == N1:
                if sm == sg and sq == Q1:
                    nmult += 1
                    r = dp(chosen)
                    if r: return (sg, list(chosen), r)
                return None
            if i == len(ws): return None
            rem = N1 - cnt; ls = sg - sm; lq = Q1 - sq
            if lq < 0 or ls * ls > rem * lq: return None
            if ls > rem * ws[-1] or ls < rem * ws[i]: return None
            w = ws[i]
            for mu in range(rem, -1, -1):
                if mu * w * w > lq: continue
                chosen.append((w, mu))
                r = go(i + 1, cnt + mu, sm + mu * w, sq + mu * w * w, chosen)
                chosen.pop()
                if r: return r
            return None
        def dp(chosen):
            st = {(0, 0): 0}
            for (w, mu) in chosen:
                for _ in range(mu):
                    nx = {}
                    for (W, A), M in st.items():
                        for (W2, A2), M2 in best1[w].items():
                            key = (W + W2, A + A2)
                            if key[0] > budget or key[1] > k: continue
                            if nx.get(key, -1) < M + M2: nx[key] = M + M2
                    st = nx
                    if not st: return None
            for (W, A), M in st.items():
                if W == budget and (k - A) % 2 == 0 and M >= k: return (W, A, M)
            return None
        r = go(0, 0, 0, 0, [])
        if r: return f"FEASIBLE s={r[0]} Y1 multiset={r[1]} (W,A,M)={r[2]}", nmult
    return "INFEASIBLE", nmult
if __name__ == "__main__":
    a = sys.argv[1:]
    v, k, lam, p, j = map(int, a[:5]); ks = [int(x) for x in a[5].split(",") if int(x) > 1]; t = int(a[6])
    r, nm = main(v, k, lam, p, j, ks, t, nodiv=len(a) > 7 and a[7] == "nodiv")
    print(r, f"[Y1 multisets meeting sum and square sum: {nm}]")
