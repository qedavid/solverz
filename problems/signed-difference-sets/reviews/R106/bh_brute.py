"""Exhaustive search for group-invariant BH(G,h): X in Z[zeta_h][G] with unimodular entries and |chi(X)|^2 = |G| for all chi.

First entry normalized to 1. G = Z_n1 x ... (shape). Prints the count of solutions. Usage: python bh_brute.py h n1 [n2 ...]"""
import itertools, sys
import numpy as np

h = int(sys.argv[1]); shape = tuple(int(t) for t in sys.argv[2:])
N = int(np.prod(shape))
roots = np.exp(2j * np.pi * np.arange(h) / h)
# character matrix: rows chi, columns group elements (row-major order of shape)
elems = list(itertools.product(*[range(m) for m in shape]))
chars = elems
M = np.array([[np.exp(2j * np.pi * sum(c[i] * g[i] / shape[i] for i in range(len(shape)))) for g in elems] for c in chars])
count = 0
first = None
rest = N - 1
# enumerate exponents for positions 1..N-1 in chunks: split into a head of up to 3 positions looped in Python
head = min(3, rest); tail = rest - head
tail_idx = np.array(list(itertools.product(range(h), repeat=tail)), dtype=np.int16) if tail > 0 else np.zeros((1, 0), dtype=np.int16)
for hv in itertools.product(range(h), repeat=head):
    E = np.concatenate([np.zeros((len(tail_idx), 1), dtype=np.int16), np.tile(np.array(hv, dtype=np.int16), (len(tail_idx), 1)), tail_idx], axis=1)
    X = roots[E]
    mag = np.abs(X @ M.T) ** 2
    ok = np.all(np.abs(mag - N) < 1e-6, axis=1)
    c = int(ok.sum())
    if c and first is None:
        first = E[np.nonzero(ok)[0][0]].tolist()
    count += c
print(f"BH(G={shape}, h={h}): {count} solutions with first entry 1" + (f"; example exponents {first}" if first else ""))
