# Cross-check of the two sextic enumerators on small fields at moderate t (where elements outside K_s exist):
# FAM2's exact variant (scratch, read-only import) vs sextic_indep.py. Counts of all z with |sigma z| = 2^t.
import sys, os, io, contextlib
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../scratch/lander/round2")))
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../scratch/lander")))
from fam2_sextic import setup_exact, enumerate_V_exact, in_subfield_s_exact
from sextic_indep import field, run
from r135lib import lowprio
lowprio()
for (r, s, t) in [(13, 7, 6), (19, 7, 6), (37, 7, 5), (13, 103, 7)]:
    F = setup_exact(r, s, t)
    sols, npat, nrep = enumerate_V_exact(F, t)
    out_f = sum(1 for a in sols if not in_subfield_s_exact(F, list(a)))
    LM, poly, how = field(r, s, t)
    buf = io.StringIO()
    tot, outside = run(r, s, t, poly, LM, log=buf, filt=False)
    print(f"K_{r*s} t={t}: FAM2 exact {len(sols)} elements ({out_f} outside K_s); R135 {tot} elements "
          f"({len(outside)} outside F in canonical patterns)", flush=True)
