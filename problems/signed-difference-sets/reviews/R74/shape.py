"""List stored objects of G2's shape: n = 4m^2, m odd > 1, U = Sylow-2 of 2-rank >= 2."""
import re, math, os
OBJ = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "objects")
def pr(x):
    out, q = [], 2
    while q*q <= x:
        if x % q == 0:
            out.append(q)
            while x % q == 0: x //= q
        q += 1
    if x > 1: out.append(x)
    return out
for fn in sorted(os.listdir(OBJ), key=lambda s: int(re.sub(r"\D","",s) or 0)):
    if not fn.endswith(".txt"): continue
    h = open(os.path.join(OBJ, fn)).readline()
    mt = re.match(r"\s*(\S+)\s*\((-?\d+),(-?\d+),(-?\d+)\)", h)
    facs = [int(x) for x in mt.group(1).replace("C","").split("x")]
    v,k,lam = map(int, mt.group(2,3,4)); n = k - lam
    if n <= 0 or n % 4 or (n//4) % 2 == 0: continue
    m = math.isqrt(n//4)
    if m*m*4 != n or m == 1: continue
    two = [f & -f for f in facs]; odd = [f//t for f,t in zip(facs,two)]
    rank2 = sum(1 for t in two if t > 1); oV = math.prod(odd)
    if rank2 < 2: continue
    expV = 1
    for o in odd: expV = expV*o//math.gcd(expV,o)
    sc = expV <= 2 or any(pow(2,j,expV) == expV-1 for j in range(1,expV))
    s2 = k + lam*(v-1); s = math.isqrt(s2)
    print(fn, facs, (v,k,lam), "s", s, "m", m, "U", sorted([t for t in two if t>1]), "V", [o for o in odd if o>1], "2sc", sc, "m pp", len(pr(m))==1, "gcd(m,v)", math.gcd(m, v))
