"""Independent re-run of psearch (global.md s.3-4): s = 0 mod 16, 16 <= s <= SMAX; report s for which every prime of
P-(s) = (s^2 - s + 2)/2 and of P+(s) = (s^2 + s + 2)/2 divides 2^s - 1.
Test used (different from psearch.py): for N < 2^64, rad(N) | M iff N | M^64 (every exponent in N is < 64).
Usage: psearch_own.py SMAX [STEP] [START]   (STEP 16 by default; STEP 4 with START 4 for the validation run)."""
import sys
from ntlib import below_normal
below_normal()

def rad_div(N, s):
    if N == 1: return True
    x = (pow(2, s, N) - 1) % N
    return pow(x, 64, N) == 0

SMAX = int(float(sys.argv[1])); STEP = int(sys.argv[2]) if len(sys.argv) > 2 else 16
START = int(sys.argv[3]) if len(sys.argv) > 3 else STEP
assert (SMAX * SMAX + SMAX + 2) // 2 < 2 ** 64
both, plus_only, minus_only, n = [], [], [], 0
for s in range(START, SMAX + 1, STEP):
    n += 1
    a = rad_div((s * s - s + 2) // 2, s)
    b = rad_div((s * s + s + 2) // 2, s)
    if a and b: both.append(s); print("BOTH", s, flush=True)
    elif a: minus_only.append(s)
    elif b: plus_only.append(s)
print(f"s = {START}..{SMAX} step {STEP}: {n} values; both: {both}; P- only: {minus_only[:50]}; P+ only: {plus_only[:50]}")
