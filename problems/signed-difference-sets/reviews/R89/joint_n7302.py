"""R5: N7302 SDS(175,151,51,[5,35]) by Rule D's joined columns with Delta enumerated (all Delta in [-5,5]^7 with
sum t/5, Delta Delta^(-1) = 4 + 51 V); also the control row of O235 (175,111,11). A Delta dies if some coset x0 gives
no joint solution. Row dies if every Delta dies (both signs of t)."""
import sys, math
from joint import joint
p, m, N = 5, 2, 7
def deltas(tot, lam):
    out = []
    def rec(pre, s, q):
        i = len(pre)
        if i == N:
            if s == tot and q == 4 + lam and all(sum(pre[j] * pre[(j + g) % N] for j in range(N)) == lam for g in range(1, N)): out.append(pre)
            return
        for z in range(-p, p + 1):
            q2 = q + z * z; s2 = s + z; r = N - i - 1
            if q2 > 4 + lam or (tot - s2) ** 2 > r * (4 + lam - q2): continue
            rec(pre + [z], s2, q2)
    rec([], 0, 0); return out
def row(k, lam):
    v = p * p * N; s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
    C = k + lam * (p - 1) - (k + lam * (p * p - 1)) // p; alive = []
    for t in (s, -s):
        Ds = deltas(t // p, lam)
        for Dl in Ds:
            dead = None
            for x0 in range(N):
                no, sols, nodes, cut = joint(p, m, C, t, Dl, x0, cap=3 * 10**6, want=1)
                if not sols and not cut: dead = (x0, no, nodes); break
            if dead is None: alive.append((t, Dl))
        print((k, lam), "t", t, "Deltas", len(Ds), "alive so far", len(alive), flush=True)
    return alive
for arg in sys.argv[1:]:
    k, lam = map(int, arg.split(","))
    al = row(k, lam); print((k, lam), "ALIVE" if al else "KILLED", al[:3], flush=True)
