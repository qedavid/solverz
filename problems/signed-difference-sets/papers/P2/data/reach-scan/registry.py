"""Rules for the reach scan: the coverage mirror's A/B rules (scratch/coverage/rules.py, imported unchanged) and
the new ones (newrules.py). FN: rule id -> fn(v, k, lam, ms, key) -> truthy certificate or None."""
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)  # rules.py: a copy of scratch/coverage/rules.py
sys.path.insert(0, HERE)

import rules  # noqa: E402

# The 27 A/B criteria of the mirror (C22 and C72 each in two rule forms); C63, IndexQ, IndexQSign, OneZero left out.
MIRROR = ["C8", "C48", "C49", "C60", "C5", "C13", "C14", "C23", "C7", "C17", "C19", "C20", "C22", "C22two", "C21",
          "C29", "C33", "C26", "C27", "C32", "C35", "C56", "C72", "C72two", "C76", "C44", "C59", "C69", "C64", "C70"]
FN = {r[0]: r[3] for r in rules.RULES if r[0] in MIRROR}
IMPORT_ERROR = None
if "REACH_MIRROR_ONLY" not in os.environ:
    try:
        import newrules  # noqa: E402
        FN.update(newrules.FN)
    except Exception as e:  # noqa: BLE001
        IMPORT_ERROR = repr(e)
