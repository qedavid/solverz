"""O4: brute force the block classification: all f = T + sum_{slopes} eps*line (each slope: absent or one of q lines, eps +-1)
with values in {0,+-1}; compare the (tau, r, support) set with s8_check.block_types(q).
Also check the step 'f in {0,+-1}, every nontrivial Fourier coefficient 0 or of modulus q, constant on lines of a slope
=> f = T + signed lines' for q = 3 by enumerating all 3^9 functions."""
import numpy as np, itertools, sys
import s8_check as s8, s8_struct as st
q = int(sys.argv[1])
L = st.lines(q)
opts = []
for d, Ls in L.items():
    o = [None] + [(i, e) for i in range(q) for e in (1, -1)]
    opts.append([np.zeros((q, q), dtype=np.int64)] + [e * Ls[i] for i in range(q) for e in (1, -1)])
found = set()
for T in range(-3, 4):
    # partial sums as an array of states, prune: |T + partial| must be reachable to {-1,0,1} with remaining slopes
    states = [(np.full((q, q), T, dtype=np.int64), 0)]
    for si, choices in enumerate(opts):
        rem = len(opts) - si - 1
        new = []
        for A, r in states:
            for ci, C in enumerate(choices):
                B = A + C
                if np.abs(B).max() > 1 + rem: continue
                new.append((B, r + (ci > 0)))
        states = new
    for A, r in states:
        if np.abs(A).max() <= 1:
            tot = int(A.sum()); assert tot % q == 0
            found.add((tot // q, r, int(np.count_nonzero(A))))
ref = s8.block_types(q)
print("q", q, "brute types", len(found), "listed", len(ref), "brute - listed:", sorted(found - ref), "listed - brute:", sorted(ref - found))
if q == 3:
    # every f: Z_3^2 -> {0,+-1}; Fourier coefficients 0 or modulus 3 on each nontrivial character, per slope all-zero or all-3
    w = np.exp(2j * np.pi / 3); cnt = 0; okc = 0
    for vals in itertools.product((-1, 0, 1), repeat=9):
        f = np.array(vals).reshape(3, 3)
        F = np.fft.fft2(f); a = np.abs(F)
        a[0, 0] = 0
        if not np.all((np.abs(a) < 1e-9) | (np.abs(a - 3) < 1e-9)): continue
        cnt += 1
        if st.decompose(f, 3, L) is not None: okc += 1
    print("q=3 functions with all nontrivial |coefficients| in {0,3}:", cnt, "decomposable as T + signed lines:", okc)
