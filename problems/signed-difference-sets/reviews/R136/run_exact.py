# Rerun divlift.py (scratch/lander/round2, read only) on a quotient with lattice.fp_enumerate replaced by the exact
# enumerator of exact_enum.py; MODE float runs the original for comparison. usage: run_exact.py MODE t mp mm N [nl]
import sys, os, io, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
R2 = os.path.abspath(os.path.join(HERE, "..", "..", "scratch", "lander", "round2"))
sys.path.insert(0, HERE); import lowprio
sys.path.insert(0, os.path.dirname(R2)); sys.path.insert(0, R2)
sys.dont_write_bytecode = True
import divlift, lattice, exact_enum
mode = sys.argv[1]; t, mp, mm, N = (int(x) for x in sys.argv[2:6]); nl = int(float(sys.argv[6])) if len(sys.argv) > 6 else 20_000_000
if mode == "exact":
    divlift.fp_enumerate = exact_enum.make(lattice.lll, lattice.NodeLimit)
    _init = divlift.Solver.__init__
    def init(self, *a, **k):
        _init(self, *a, **k); self.use_vadic = False      # the 2-adic path is float too: never take it
    divlift.Solver.__init__ = init
print(f"MODE {mode}")
divlift.run_one(divlift.find_params(t, mp, mm), N, node_limit=nl)
