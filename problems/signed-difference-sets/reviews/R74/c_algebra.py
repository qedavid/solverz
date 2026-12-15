"""Exhaustive check of C2 (triple product) in F2[Z_q] and of C3 (index <= 2, every channel = Y0 or Y') for
E = C2^2 and C2^3. y unitary: y * y^(-1) = 1. C2: y0, yt, ys, y0+yt+ys unitary => (y0+yt)(y0+ys)(yt+ys) = 0.
C3 (2 primitive mod q): for E = C2^3, unitary y_e (e in E) with y0+ya+yb+y(a+b) = 0 for all a != b nonzero:
H = {e : y_e = y0} has index <= 2 and the y_e off H are all equal."""
import itertools, sys

def mul(a, b, q):
    r = 0
    for i in range(q):
        if a >> i & 1:
            r ^= ((b << i) | (b >> (q - i))) & ((1 << q) - 1)
    return r

def inv(a, q):
    r = 0
    for i in range(q):
        if a >> i & 1: r |= 1 << ((-i) % q)
    return r

def unitary(q):
    return [a for a in range(1 << q) if mul(a, inv(a, q), q) == 1]

for q in (3, 5, 7, 9, 11, 13, 15):
    Ug = unitary(q); Us = set(Ug)
    prim = len({pow(2, j, q) for j in range(q)}) == q - 1
    bad = 0; tested = 0
    for y0, yt, ys in itertools.product(Ug, repeat=3):
        if (y0 ^ yt ^ ys) not in Us: continue
        tested += 1
        if mul(mul(y0 ^ yt, y0 ^ ys, q), yt ^ ys, q) != 0: bad += 1
    line = f"q={q} 2prim={prim} |unitary|={len(Ug)} C2 triples={tested} violations={bad}"
    if prim:
        # C3 on E = C2^3: y on 0, e1, e2, e4 free, rest by the relations
        bad3 = cnt = 0
        for y0, y1, y2, y4 in itertools.product(Ug, repeat=4):
            y = {0: y0, 1: y1, 2: y2, 4: y4}
            y[3] = y0 ^ y1 ^ y2; y[5] = y0 ^ y1 ^ y4; y[6] = y0 ^ y2 ^ y4; y[7] = y1 ^ y2 ^ y4
            if not all(y[e] in Us for e in y): continue
            # all 7 four-element relations
            assert all(y[0] ^ y[a] ^ y[b] ^ y[a ^ b] == 0 for a in range(1, 8) for b in range(1, 8) if a != b)
            cnt += 1
            H = [e for e in range(8) if y[e] == y0]
            off = {y[e] for e in range(8) if y[e] != y0}
            closed = all((a ^ b) in H for a in H for b in H)
            if not (closed and len(H) >= 4 and len(off) <= 1): bad3 += 1
        line += f" | C3 systems on C2^3={cnt} violations={bad3}"
    print(line, flush=True)
