# (a) every sieve rule of g2_psieve.py is sound (checked with own orders); (b) own brute-force radical test
# (N | (2^s - 1)^k, k = bit length of N; no gcd loop, no sieve) on s = 0 mod 4 up to SB, modes plus/minus/both;
# (c) own brute force on the top window s in [2^37 - 16*TW, 2^37 - 16], mode both.
import sys, math, time
sys.path.insert(0, '.')
import lowprio
from r136nt import mult_order
SRC = sys.argv[1]; SB = int(float(sys.argv[2])); TW = int(float(sys.argv[3]))
src = open(SRC).read().split("def ok_part")[0]
sys.argv = ["g2_psieve.py", "100", "16", "both"]
ns = {}; exec(compile(src, SRC, "exec"), ns)
rules = ns["rules"]; bad = 0
for (p, c, M, rc) in rules:
    s = 16 * c
    Np = (s*s + s + 2)//2; Nm = (s*s - s + 2)//2
    o = mult_order(2, p); g = o // math.gcd(o, 16)
    if (Np * Nm) % p or M != p * g or rc % p != c % p or rc % g or g == 1: bad += 1
print(f"(a) {len(rules)} rules checked, unsound: {bad}", flush=True)
def passes(N, s):
    if N == 1: return True
    x = (pow(2, s, N) - 1) % N
    return pow(x, N.bit_length(), N) == 0
for mode in ("plus", "minus", "both"):
    hits = []
    for s in range(4, SB + 1, 4):
        Np = (s*s + s + 2)//2; Nm = (s*s - s + 2)//2
        Ns = {"plus": (Np,), "minus": (Nm,), "both": (Np, Nm)}[mode]
        if all(passes(N, s) for N in Ns): hits.append(s)
    print(f"(b) mode {mode}, s = 0 mod 4, s <= {SB}: hits {hits}", flush=True)
t0 = time.time(); hits = []; top = 2**37 - 16
for s in range(top - 16*(TW - 1), top + 1, 16):
    Np = (s*s + s + 2)//2
    if not passes(Np, s): continue
    Nm = (s*s - s + 2)//2
    if passes(Nm, s): hits.append(s)
print(f"(c) mode both, s in [{top - 16*(TW-1)}, {top}] step 16: hits {hits} ({time.time()-t0:.0f}s)")
