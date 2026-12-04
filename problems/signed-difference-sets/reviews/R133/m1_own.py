"""m = 1, t = T0..T1: factor w0, w1 separately (own Pollard rho), every abelian H, Lemma S / S' verdict
(lemma_s_own.lemma_s); also F's parity (R1 says a biplane needs F odd)."""
import sys
from ntlib import below_normal, factor, partitions
from lemma_s_own import lemma_s
below_normal()
for t in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    w0 = 2 ** (2*t-1) + 2 ** (t-1) + 1; w1 = 2 ** (2*t-1) - 2 ** (t-1) + 1
    fac = factor(w0); [fac.__setitem__(p, fac.get(p, 0) + a) for p, a in factor(w1).items()]
    groups = [[]]
    for p, a in sorted(fac.items()):
        groups = [g + [p ** e for e in part] for g in groups for part in partitions(a)]
    for g in groups:
        F, why = lemma_s(t, 1, g)
        print(f"t={t} w={fac} H={'x'.join(map(str, sorted(g)))} F {'odd' if F % 2 else 'even'}: {why or 'pass'}", flush=True)
