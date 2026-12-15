"""C1, C2, C3 and the real-level join on the known sets O130 ((80,50,14) on Z4 x Z20) and O215 ((160,40,4) on Z2 x Z80):
the real channels of the actual set must satisfy C1 (all x), C2 (mod 2), C3 (classes) and be a solution of the join."""
import math, itertools, os, re
import numpy as np
from join_check import orbits, enum_list, translates
from c_alg_lib import mul
OBJ = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "objects")

def load_obj(fn):
    with open(os.path.join(OBJ, fn)) as f:
        head = f.readline()
        mt = re.match(r"\s*(\S+)\s*\((-?\d+),(-?\d+),(-?\d+)\)", head)
        facs = [int(x) for x in mt.group(1).replace("C", "").split("x")]
        pts = []
        for line in f:
            p = line.split()
            if p: pts.append((tuple(int(x) for x in p[:-1]), 1 if p[-1] == "+" else -1))
    return facs, tuple(int(mt.group(i)) for i in (2, 3, 4)), pts

def run(fn, q, p, m):
    facs, (v, k, lam), pts = load_obj(fn)
    two = [f & -f for f in facs]
    U = [t for t in two if t > 1]; oU = math.prod(U); c = oU // 4
    s = sum(sg for _, sg in pts); sgn = 1 if s > 0 else -1; s = abs(s)
    # coordinates: U-part (i mod two_j), V-part: x = sum over factors of (i mod odd_j) embedded in Z_q (one odd factor)
    odd = [f // t for f, t in zip(facs, two)]
    assert sorted(o for o in odd if o > 1) == [q]
    jq = [j for j, o in enumerate(odd) if o > 1][0]
    Ufac = [(j, t) for j, t in enumerate(two) if t > 1]
    X = {}  # real channels X_eps(x), eps in {0,1}^rank, over the full U
    for eps in itertools.product((0, 1), repeat=len(Ufac)):
        vec = np.zeros(q, dtype=np.int64)
        for coord, sg in pts:
            sign = (-1) ** sum(e * (coord[j] % t) for e, (j, t) in zip(eps, Ufac))
            vec[coord[jq] % q] += sgn * sg * sign
        X[eps] = vec
    keys = list(X)
    # C1
    c1 = all((np.abs(X[a]) + np.abs(X[b]) <= oU).all() for a in keys for b in keys if a != b)
    assert all((X[e] % 2 == 0).all() for e in keys)
    Y = {e: X[e] // 2 for e in keys}
    bits = {e: sum(int(Y[e][i]) % 2 << i for i in range(q)) for e in keys}
    z = keys[0]
    # C2 on every order-4 subgroup {0, a, b, a+b}
    c2 = True
    for a, b in itertools.combinations(keys[1:], 2):
        ab = tuple((x + y) % 2 for x, y in zip(a, b))
        assert bits[z] ^ bits[a] ^ bits[b] ^ bits[ab] == 0
        c2 &= mul(mul(bits[z] ^ bits[a], bits[z] ^ bits[b], q), bits[z] ^ bits[ab], q) == 0
    H = [e for e in keys if bits[e] == bits[z]]
    # join membership: translate so that Y0 is orbit-constant about 0
    els, orbs = orbits([q], p)
    lamp = lam * oU // 4
    L0 = enum_list([q], orbs, q, s // 2, m * m + lamp, lamp, oU // 2)
    L1 = enum_list([q], orbs, q, m, m * m, 0, oU // 2)
    C = set()
    for y in L1: C |= translates(y, [q], els)
    member = False
    for h in range(q):
        Ys = {e: np.roll(Y[e], -h) for e in keys}
        if any((Ys[z] == y0).all() for y0 in L0):
            ok1 = all(tuple(Ys[e]) in C for e in keys[1:])
            box = True
            if len(keys) == 4:
                y0, y1, y2, y3 = (Ys[e] for e in keys)
                box = all((np.abs(y0 + t1 * y1 + t2 * y2 + t1 * t2 * y3) <= 2 * c).all() for t1 in (1, -1) for t2 in (1, -1))
            member |= ok1 and box
    print(fn, "U", U, "V Z%d" % q, "C1:", c1, "C2:", c2, "|H| =", len(H), "of", len(keys),
          "classes mod 2:", len({bits[e] for e in keys}), "join member:", member)
    for e in keys: print("   ", e, Y[e])

run("O130.txt", 5, 3, 3)
run("O215.txt", 5, 3, 3)
