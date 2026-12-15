"""Rerun F3's program (blockmilp.build, USE_B = True, PUSH from argv) on rows and record HiGHS's own status message,
to tell kInfeasible from kModelError (scipy maps both to status 2).  python rehighs.py OUT.jsonl CAP PUSH ID..."""
import sys, os, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.normpath(os.path.join(HERE, '..', '..', '..', 'ideator', '2026-11-17-deeper', 'F3-classify')))
import blockmilp, fibre, drv
from scipy.optimize import milp, LinearConstraint, Bounds
outf, cap, push = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
blockmilp.USE_B = True; blockmilp.PUSH = push
T = drv.table()
for id_ in sys.argv[4:]:
    st, v, k, lam, fac = T[id_]; r = fibre.Row(v, k, lam, fac)
    for tau, dlt in r.taus:
        B = blockmilp.build(r, tau, dlt); n = B['ny'] + 2 * B['npt']; nw = B['nw']
        wbd = np.array(B['wb']) if nw else np.zeros(0)
        t0 = time.time()
        res = milp(c=np.zeros(n + nw), constraints=LinearConstraint(B['A'], B['lo'], B['hi']), integrality=np.ones(n + nw),
                   bounds=Bounds(np.concatenate([np.zeros(n), -wbd]), np.concatenate([np.ones(n), wbd])),
                   options=dict(time_limit=cap, presolve=True))
        out = dict(id=id_, tau=tau, push=push, status=int(res.status), message=res.message, secs=round(time.time() - t0, 1),
                   rows=int(B['A'].shape[0]), cols=int(n + nw))
        open(outf, 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
