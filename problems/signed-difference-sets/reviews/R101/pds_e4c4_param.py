"""Third, structural check for G = C2^4 x C4 (z = (0,2), Omega = E x {0,2} = the involutions plus 0).
A regular (64,21,8,6) PDS P is a union of generator classes: A = P n Omega, and order-4 classes {g, g+z} with images B_E in
Omega/<z> ~ C2^4. Characters with chi(z) = -1 vanish on every order-4 class, so they see only A; characters trivial on z are
(psi, eps) and give psi(A) + 2 eps psi(B_E). Hence (|A|,|B|) in {(13,4),(9,6)}, psi(B_E) in {0, +-2} for psi != 1, and
psi(A) = 1 where psi(B_E) = +-2, psi(A) in {5,-3} elsewhere (also on all 16 characters of Omega with psi(z) = -1).
We enumerate B_E, then decide A by Fourier inversion on Omega (A in {0,1}^Omega, 0 not in A)."""
import itertools
import numpy as np, sys
K, R, S = (int(x) for x in sys.argv[1:4])  # k, eigenvalues r > s

E = list(itertools.product(range(2), repeat=4))           # Omega/<z>
Om = [(e, t) for t in range(2) for e in E]                 # Omega = E x {0, z}; t = 1 means + z
dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % 2
H16 = np.array([[(-1) ** dot(a, b) for b in E] for a in E])   # characters of C2^4
# characters of Omega: (a, s): (e, t) -> (-1)^(a.e + s t); s = 1 means psi(z) = -1
chars = [(a, s) for s in range(2) for a in E]
H32 = np.array([[(-1) ** ((dot(a, e) + s * t) % 2) for (e, t) in Om] for (a, s) in chars])
odd = [i for i, (a, s) in enumerate(chars) if s == 1]
evn = [i for i, (a, s) in enumerate(chars) if s == 0]       # evn[0] is the trivial character
zero_idx = Om.index((E[0], 0))

found, nB = 0, 0
for size in range(0, K // 2 + 1):
    if K - 4 * size not in (R, S): continue
    for BE in itertools.combinations(range(16), size):
        v = H16[:, list(BE)].sum(axis=1)
        if not np.all(np.isin(v[1:], (0, (R - S) // 4, -(R - S) // 4))): continue
        nB += 1
        sizeA = K - 2 * size
        # choices per character of Omega: trivial -> |A|; even nontrivial -> {1} if v != 0 else {5,-3}; odd -> {5,-3}
        opts = []
        for i, (a, s) in enumerate(chars):
            if s == 0 and a == E[0]: opts.append((sizeA,))
            elif s == 0: opts.append(((R + S) // 2,) if v[E.index(a)] != 0 else (R, S))
            else: opts.append((R, S))
        free = [i for i, o in enumerate(opts) if len(o) == 2]
        base = np.array([o[0] for o in opts], dtype=np.int64)
        # vectorised over all 2^len(free) value vectors: indicator = H32^T vals / 32 must be 0/1 with 0 not in A
        n = len(free)
        for chunk in range(0, 1 << n, 1 << 16):
            idx = np.arange(chunk, min(chunk + (1 << 16), 1 << n))
            vals = np.tile(base, (len(idx), 1))
            for j, i in enumerate(free):
                vals[:, i] = np.where((idx >> j) & 1, S, R)
            ind = vals @ H32            # 32 * 1_A(x)
            ok = np.all((ind == 0) | (ind == 32), axis=1) & (ind[:, zero_idx] == 0)
            found += int(ok.sum())
print(K, R, S, "C2^4 x C4: admissible B_E sets", nB, "; (A, B_E) solutions", found)
