# Where does COMPUTE's lattice.fp_enumerate (float centre and radius) start to undercount? Run FAM2's
# perfect_functions (which uses it) for s in {7, 23, 103} and growing t, against the exact count from
# mr2_direct.perfect (definition, exact arithmetic). Read-only use of scratch code.
import sys, os, io, contextlib
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../scratch/lander/round2")))
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../scratch/lander")))
from fam2_perfect import perfect_functions
from mr2_direct import perfect
from r135lib import lowprio
lowprio()
for s in (7, 23, 103):
    for t in (8, 12, 16, 20, 24, 28, 32, 36, 40, 43):
        ex = len(perfect(s, t)[2])
        with contextlib.redirect_stdout(io.StringIO()):
            res = perfect_functions(s, t)
        n = len(res[0]["sols"])
        print(f"s={s} t={t}: exact {ex}, fp_enumerate route {n}{'  UNDERCOUNT' if n < ex else ''}", flush=True)
