import sys, json, time
import join as J, spec3 as spec
spec.install(hybrid_sec=float(sys.argv[2]) if len(sys.argv) > 2 else 0.0)
v, k, lam, inv = sys.argv[1].split(':'); inv = [int(x) for x in inv.split(',')]
t0 = time.time()
r = J.decide(inv, int(k), int(lam), caps=dict(list_sec=300, join_sec=120, list_nodes=30_000_000))
r['wall'] = round(time.time() - t0, 1)
print(json.dumps(r, default=str))
