"""Positive control for z4check.join: D = E (x) F on Z4 x Z13, E = (1,1,1,-1), F a CW(13, 9) fixed by x -> 3x; (52, 36, 0)."""
import numpy as np
from z4check import orbit_list, join
Fs = orbit_list(13, 3, 3, 9, 0, 1)
print('CW(13,9) orbit-constant at 0:', len(Fs))
F = Fs[0]; E = np.array([1, 1, 1, -1]); D = np.outer(E, F)
F2 = np.fft.fft2(D); assert np.allclose(np.abs(F2) ** 2, 36), 'not a GW'
W = np.roll(D, 1, axis=0)  # translate so that W(1) = W(3)
assert np.array_equal(W[1], W[3])
Y0 = W.sum(0) // 2; Ys = (W[0] - W[1] + W[2] - W[3]) // 2; T = (W[0] - W[2]) // 2
print('channels', Y0, Ys, T)
print('join (|L1|, |L0|, solutions, product found):', join(13, 3, 3, 6, 0, 4, 36, want=(tuple(Y0), tuple(Ys), tuple(T))))
