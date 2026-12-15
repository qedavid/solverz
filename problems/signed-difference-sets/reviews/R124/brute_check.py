"""Positive control for the root-first brute force: it must find Y where the DFS brute force and the engine do."""
import lowprio
import engine as eng
from validate_regime2 import brute
for args in [(42, 36, 0, 3, 1, (7,), 1), (42, 21, 3, 3, 1, (7,), 1), (24, 16, 4, 3, 1, (4,), 1), (18, 9, 0, 3, 1, (3,), 1)]:
    try:
        P = eng.setup(*args)
    except AssertionError:
        print(args, "not valid parameters"); continue
    print(args, "brute", brute(P), "engine", eng.decide(*args)[0]["verdict"], flush=True)
