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
