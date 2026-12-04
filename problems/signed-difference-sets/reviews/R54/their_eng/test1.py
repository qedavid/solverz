# Compare spectral lists with join.py's enumeration on rows where the latter completes.
import sys, time, json
import numpy as np
import join as J, spec2 as spec
def cmp_row(inv, k, lam, sec=60):
    row = J.Row(inv, k, lam)
    caps = dict(J.CAPS, list_sec=sec, list_nodes=30_000_000)
    out = []
    t0 = time.time(); ok1, c1 = spec.ORIG_CO(row, time.time() + sec, caps, True); t1 = time.time() - t0
    t0 = time.time(); ok2, c2 = spec.contraction_list_spec(row, time.time() + sec, caps, True); t2 = time.time() - t0
    s1 = {tuple(int(x) for x in c) for c in c1}; s2 = {tuple(int(x) for x in c) for c in c2}
    out.append(('contr', ok1, len(s1), round(t1, 2), ok2, len(s2), round(t2, 2), 'EQUAL' if s1 == s2 else ('n/a' if not (ok1 and ok2) else 'DIFF'), spec.STATS.get('contr')))
    seen = set()
    for cl in sorted(row.classes(), key=lambda c: c['u']):
        if cl['u'] in seen: continue
        seen.add(cl['u'])
        t0 = time.time()
        try: ok1, X1, i1 = spec.ORIG_CH(row, cl, time.time() + sec, caps)
        except J.Cut as e: ok1, X1, i1 = False, None, str(e)
        t1 = time.time() - t0
        t0 = time.time(); ok2, X2, i2 = spec.channel_list_spec(row, cl, time.time() + sec, caps); t2 = time.time() - t0
        if ok1 and ok2:
            a = {x.tobytes() for x in X1.astype(np.int64)}; b = {x.tobytes() for x in X2.astype(np.int64)}
            verdict = 'EQUAL' if a == b else f'DIFF {len(a - b)} missing, {len(b - a)} extra'
        else: verdict = 'n/a'
        out.append((cl['u'], ok1, None if X1 is None else len(X1), round(t1, 2), ok2, None if X2 is None else len(X2), round(t2, 2), verdict, i2.get('spec'), i2.get('cut'), i2.get('mode')))
    return out
if __name__ == '__main__':
    for arg in sys.argv[1:]:
        v, k, lam, inv = arg.split(':')
        inv = [int(x) for x in inv.split(',')]
        print(arg, flush=True)
        for o in cmp_row(inv, int(k), int(lam)): print('   ', o, flush=True)
