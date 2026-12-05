import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'eng_copy'))
import pj, pj2
for key, mode in [('SDS(297,120,39,[3,99])', 'x')] if False else []: pass
for rid, key, mode in [('N23897', sys.argv[1], 'pj2'), ('N23909', sys.argv[2], 'pj2'), ('N33277', sys.argv[3], 'pj')]:
    inv, k, lam = pj.J.parse_key(key)
    r = pj2.decide(inv, k, lam, 12, 25, caps=dict(tag='r3')) if mode == 'pj2' else pj.decide(inv, k, lam, 40, 25, caps=dict(tag='r3'))
    print(json.dumps(dict(id=rid, mode=mode, status=r.get('status'), reason=r.get('reason')), default=str), flush=True)
