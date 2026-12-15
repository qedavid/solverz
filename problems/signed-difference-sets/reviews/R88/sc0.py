"""Refuter R4Q: SC0's first filter, own code. Y = contraction to Z_p through a Z_{p^a} factor (a >= 2); C3 on Z_p,
no multipliers; SC0 needs at most one Y_j not divisible by p (q^(p-1) != 1 mod p^2 for primes q != p of n)."""
import sys, math
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from q2 import list_Z
from grp import parse, primes_of
for key, p in [(a, int(b)) for a, b in (x.split("@") for x in sys.argv[1:])]:
    v, k, lam, ds = parse(key); n = k - lam; s = math.isqrt(k + lam * (v - 1))
    assert s * s == k + lam * (v - 1) and any(d % (p * p) == 0 for d in ds)
    hyp = all(pow(q, p - 1, p * p) != 1 for q in primes_of(n) if q != p)
    try:
        Ys = list_Z(p, [1], s, v, k, lam, n, cap=5 * 10 ** 6)
    except RuntimeError:
        print(key, "cap", flush=True); continue
    live = [Y for Y in Ys if sum(1 for y in Y if y % p) <= 1]
    print(key, "p", p, "hyp", hyp, "#Y", len(Ys), "#pass", len(live), "pass-multisets", sorted({tuple(sorted(Y)) for Y in live})[:3], flush=True)
