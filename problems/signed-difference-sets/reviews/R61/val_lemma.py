# Lemma lists (n square, every prime of n self-conjugate mod d: alpha = sqrt(n) * root of unity) vs own Rust FP, phi(d) <= 12.
import subprocess
from qimg import lemma_list, selfconj, factor, phi
EXE = r'problems/signed-difference-sets/scratch/parallel/round2/H90/fpl/target/release/fpl.exe'
tot = bad = capped = 0
for d in range(3, 61):
    if phi(d) > 12 or phi(d) < 4: continue
    for n in (4, 9, 16, 25, 36, 49, 64, 81, 100):
        if not all(selfconj(p, d) for p in factor(n)): continue
        if phi(d) * n > 200: continue
        out = subprocess.run([EXE, str(d), str(n), '3000000000'], capture_output=True, text=True).stdout.splitlines()
        if not out[0].endswith('COMPLETE'): capped += 1; continue
        A = sorted(tuple(int(t) for t in l.split()) for l in out[1:]); B = sorted(lemma_list(d, n)); tot += 1
        print('case', d, n, len(A), len(B), 'OK' if A == B else 'DIFF', flush=True); bad += A != B
print('cases', tot, 'bad', bad, 'capped', capped)
