# Validate fpl.exe (Rust) against qimg.fp_list (exact Fractions) and lemma lists.
import subprocess, sys
from qimg import fp_list, lemma_list, selfconj, factor, phi
EXE = r'problems/signed-difference-sets/scratch/parallel/round2/H90/fpl/target/release/fpl.exe'
def fpl(d, n):
    out = subprocess.run([EXE, str(d), str(n)], capture_output=True, text=True).stdout.splitlines()
    assert out[0].endswith('COMPLETE'), out[0]
    return sorted(tuple(int(t) for t in l.split()) for l in out[1:])
bad = tot = 0
for d in range(2, 25):
    for n in range(1, {1: 80, 2: 80, 4: 60, 6: 25, 8: 9}.get(phi(d), 0)):
        A = fpl(d, n); B = sorted(fp_list(d, n)); tot += 1
        print('case', d, n, len(A), len(B), flush=True)
        if A != B: bad += 1; print('DIFF', d, n, len(A), len(B))
for d in (25, 27, 32, 33, 35, 40, 44, 50):
    for n in (4, 16, 25, 100):
        if all(selfconj(p, d) for p in factor(n)):
            A = fpl(d, n); B = sorted(lemma_list(d, n)); tot += 1
            if A != B: bad += 1; print('LEMMA DIFF', d, n, len(A), len(B))
print('cases', tot, 'bad', bad)
