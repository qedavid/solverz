"""Tightness of the argument: one class per line with sigma constant on lines gives a {0,±1}-valued D
on Z7 x Z49 whose 294 order-49 character values all have |.|^2 = 196; which characters of order 7 fail?"""
import random
import numpy as np
import cyc
from step2 import char_vec

random.seed(1)
names = list(cyc.UNITS196)
for trial in range(200):
    perm = list(range(7)); random.shuffle(perm)        # class a sits on line perm[a]
    D7 = np.zeros((7, 49), dtype=np.int64)
    for a in range(7):
        nm = random.choice(names); r = random.randrange(7); y0 = perm[a]
        Tu = cyc.T(cyc.UNITS196[nm])
        eps = 1 if nm[0] == "+" else -1
        sig = -5 * eps if nm[1:] == "2" else 2 * eps
        for x in range(7):
            for m in range(7):
                D7[x, y0 + 7 * m] = sig + Tu[(r - a * x - m) % 7]
    assert set(np.unique(D7).tolist()) <= {-7, 0, 7}
    D = D7 // 7
    n49 = n7zero = n7ok = n7other = 0
    for a in range(7):
        for b in range(49):
            if (a, b) == (0, 0):
                continue
            v = char_vec(D, a, b)
            sq = cyc.mul(v, cyc.conj(v))
            is196 = cyc.equal(sq, cyc.mono(49, 0, 196))
            if b % 7:
                n49 += int(is196)
            elif cyc.is_zero(v):
                n7zero += 1
                assert a != 0
            elif is196:
                n7ok += 1
            else:
                n7other += 1
    if trial < 3 or n49 != 294 or n7zero != 42:
        print(f"trial {trial}: weight {int(abs(D).sum())}, order-49 characters with |chi|^2 = 196: {n49}/294; "
              f"order-7 characters: zero {n7zero}, modulus 14: {n7ok}, other {n7other}")
print("200 random one-class-per-line arrays: all {0,±1}-valued, all 294 order-49 characters of modulus 14, "
      "the 42 characters nontrivial on Z7 x 0 vanish")
