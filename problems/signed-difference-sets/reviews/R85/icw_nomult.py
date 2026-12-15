# Multiplier-free check on Z_a x Z_b (gcd 1, p self-conjugate mod a and mod b): the contractions are rigid,
# so after translation and sign: row sums r*[i=0], column sums r*[j=0], r = sqrt(N). Enumerate all a x b integer
# arrays with |entry| <= box, those margins and energy N (DFS cell by cell, margin and energy pruning),
# then test the full autocorrelation on Z_a x Z_b. No cap.
import sys, math, itertools
import numpy as np
def run(a, b, N, box):
    r = math.isqrt(N); assert r*r == N
    rowt = [r] + [0]*(a-1); colt = [r] + [0]*(b-1)
    Y = np.zeros((a, b), dtype=np.int64)
    sols = []; leaves = [0]
    cells = [(i, j) for j in range(b) for i in range(a)]   # column-major
    rows = [0]*a; cols = [0]*b
    # remaining capacity per row: number of unassigned cells in row i after position
    def rec(k, rem):
        if k == len(cells):
            if rem == 0 and rows == rowt and cols == colt:
                leaves[0] += 1
                F = np.fft.fft2(Y)
                if np.allclose(np.abs(F)**2, N, atol=1e-6): sols.append(Y.copy())
            return
        i, j = cells[k]
        last_in_col = (i == a-1); last_in_row = (j == b-1)
        unass_col_after = a-1-i      # cells left in column j after this one
        unass_row_after = b-1-j
        for v in range(-box, box+1):
            if v*v > rem: continue
            nc = cols[j] + v; nr = rows[i] + v
            if abs(colt[j]-nc) > box*unass_col_after: continue
            if abs(rowt[i]-nr) > box*unass_row_after: continue
            # energy needed to fix the column remainder: (colt-nc)^2/unass
            need = 0
            if unass_col_after: need = math.ceil((colt[j]-nc)**2 / unass_col_after)
            if need > rem - v*v: continue
            Y[i, j] = v; cols[j] = nc; rows[i] = nr
            rec(k+1, rem - v*v)
            Y[i, j] = 0; cols[j] -= v; rows[i] -= v
    rec(0, N)
    return sols, leaves[0]
if __name__ == '__main__':
    for spec in sys.argv[1:]:
        a, b, N, box = map(int, spec.split(','))
        sols, leaves = run(a, b, N, box)
        print(f'Z_{a} x Z_{b} N={N} box={box}: {len(sols)} solutions over {leaves} margin-feasible arrays',
              [sorted(set(abs(int(v)) for v in s.flatten())) for s in sols[:4]])
