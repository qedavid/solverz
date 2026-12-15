"""Run pmilp.solve_piece in a worker process, so a native HiGHS crash only loses that piece (verdict: unknown)."""
from concurrent.futures import ProcessPoolExecutor
from concurrent.futures.process import BrokenProcessPool

_pool = None


def _work(inv, own, sg, tl):
    from grp import Ab
    from fmilp import classes
    from pmilp import solve_piece
    N = Ab(list(inv))
    cls = classes(N)
    A, st = solve_piece(N, cls, list(own), sg, tl)
    return (None if A is None else A.tolist()), int(st)


def safe_solve(inv, own, sg, tl):
    """returns (A or None, status); status -1 = crashed."""
    global _pool
    import numpy as np
    for attempt in range(2):
        if _pool is None:
            _pool = ProcessPoolExecutor(max_workers=1)
        try:
            A, st = _pool.submit(_work, tuple(inv), tuple(own), sg, tl).result(timeout=tl * 5 + 60)
            return (None if A is None else np.array(A)), st
        except BrokenProcessPool:
            _pool = None
            return None, -1
        except Exception:
            try:
                _pool.shutdown(wait=False, cancel_futures=True)
            except Exception:
                pass
            _pool = None
            return None, -1
    return None, -1
