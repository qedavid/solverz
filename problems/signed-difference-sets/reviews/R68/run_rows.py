"""Run sct on the H100 rows; one line per row to the out file. usage: run_rows.py out.tsv tlimit ID[:chain] ...
chain as j.p,j.p,... (coordinate index . prime), default sct.default_chain."""
import sys, time, math, json
import sct
from rowlib import load
R = {x['id']: x for x in load()}
out, tl = sys.argv[1], float(sys.argv[2])
for spec in sys.argv[3:]:
    rid, _, ch = spec.partition(':'); ch, _, mflag = ch.partition(':')
    x = R[rid]; dims = list(x['g']); n = x['k'] - x['l']; rn = math.isqrt(n)
    chain = [tuple(int(t) for t in s.split('.')) for s in ch.split(',')] if ch else None
    lists = (lambda w: sct.n100_list(w)) if n == 100 else (lambda w, rn=rn: sct.rigid_list(w, rn))
    t0 = time.time(); logs = []
    try:
        sols, st = sct.run(dims, x['k'], x['l'], lists, chain=chain, tlimit=tl, mult=('m' in mflag), counts=('c' in mflag), log=lambda m: (logs.append(m), print(rid, m, flush=True)))
        good = [D for D in sols if sct.is_sds(D, dims, x['k'], x['l'])]
        res = 'FOUND' if good else ('BAD' if sols else 'NONE')
        extra = json.dumps(good[0].tolist()) if good else ''
    except RuntimeError as e:
        res, st, extra = 'CUT', [], repr(e)
    with open(out, 'a') as f:
        f.write('\t'.join([rid, x['key'], x['status'], res, f'{time.time()-t0:.1f}', json.dumps(st), extra]) + '\n')
    print(rid, res, f'{time.time()-t0:.1f}s', flush=True)
