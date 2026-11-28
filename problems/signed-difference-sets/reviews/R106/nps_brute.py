"""Exhaustive search for almost m-ary nearly perfect sequences of type -1 on Z_v: a(0) = 0 (shift), a(1) = 1 (scale),
other entries m-th roots, autocorrelation -1 at every nonzero shift (equivalently |a^(k)|^2 = v for k != 0, sum a = 0).
Usage: python nps_brute.py m v"""
import itertools, sys
import numpy as np
m = int(sys.argv[1]); v = int(sys.argv[2])
roots = np.exp(2j * np.pi * np.arange(m) / m)
F = np.exp(2j * np.pi * np.arange(v)[:, None] * np.arange(v)[None, :] / v)
free = v - 2
head = min(3, free); tail = free - head
T = np.array(list(itertools.product(range(m), repeat=tail)), dtype=np.int16) if tail else np.zeros((1, 0), dtype=np.int16)
count = 0; ex = None
for hv in itertools.product(range(m), repeat=head):
    E = np.concatenate([np.tile(np.array(hv, dtype=np.int16), (len(T), 1)), T], axis=1)
    X = np.concatenate([np.zeros((len(T), 1)), np.ones((len(T), 1)), roots[E]], axis=1)
    mag = np.abs(X @ F.T) ** 2
    ok = (mag[:, 0] < 1e-6) & np.all(np.abs(mag[:, 1:] - v) < 1e-6, axis=1)
    c = int(ok.sum()); count += c
    if c and ex is None:
        ex = E[np.nonzero(ok)[0][0]].tolist()
print(f"almost {m}-ary NPS type -1, v={v}: {count} (normalized)" + (f", e.g. exponents after 0,1: {ex}" if ex else ""))
