"""Independent search for C106 on Z140: W on Z7 x Z5, |W| <= 2, W(4b, a) = W(b, a), autocorrelation 121 delta.
Also a control: the same search with n and box where solutions are planted must find them."""
import itertools, sys
import numpy as np
O = [[0], [1, 2, 4], [3, 5, 6]]
def search(n, c, verbose=True):
    # R on Z7 fixed by x4: values r0, r1, r2 with |r| <= 5c
    z7 = np.exp(2j * np.pi * np.arange(7) / 7)
    eta = np.array([[sum(z7[(j * b) % 7] for b in Oi) for Oi in O] for j in range(7)])  # 7 x 3
    Rs = []
    B = 5 * c
    for r in itertools.product(range(-B, B + 1), repeat=3):
        Rh = eta @ np.array(r)
        if np.allclose(np.abs(Rh) ** 2, n): Rs.append(r)
    vecs = np.array(list(itertools.product(range(-c, c + 1), repeat=5)))
    F5 = np.exp(-2j * np.pi * np.outer(np.arange(5), np.arange(5)) / 5)
    vh = vecs @ F5  # DFT over Z5 of each column vector
    sums = vecs.sum(1); sq = (vecs ** 2).sum(1)
    sols = []
    for r in Rs:
        i0 = np.where(sums == r[0])[0]; i1 = np.where(sums == r[1])[0]; i2 = np.where(sums == r[2])[0]
        for a in i0:
            for b in i1:
                rest = n - sq[a] - 3 * sq[b]
                if rest < 0: continue
                cand = i2[3 * sq[i2] == rest]
                if len(cand) == 0: continue
                # W^(j, l) = w0^(l) + eta1(j) w1^(l) + eta2(j) w2^(l)
                base = vh[a][None, :] + eta[:, 1][:, None] * vh[b][None, :]  # 7 x 5
                tot = base[None, :, :] + eta[None, :, 2][..., None] * vh[cand][:, None, :]  # m x 7 x 5
                ok = np.all(np.abs(np.abs(tot) ** 2 - n) < 1e-6, axis=(1, 2))
                for idx in cand[ok]: sols.append((r, vecs[a], vecs[b], vecs[idx]))
    if verbose: print(f'n={n} c={c}: R solutions {len(Rs)}: {Rs[:8]}; W solutions {len(sols)}')
    return Rs, sols
if __name__ == '__main__':
    search(1, 1); search(4, 2); search(9, 2); search(121, 2)
