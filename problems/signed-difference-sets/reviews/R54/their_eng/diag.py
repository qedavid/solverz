import sys, time, json
import join as J, spec2 as spec
v, k, lam, inv = sys.argv[1].split(':'); inv = [int(x) for x in inv.split(',')]
row = J.Row(inv, int(k), int(lam)); caps = dict(J.CAPS)
sec = float(sys.argv[2]) if len(sys.argv) > 2 else 60
t0 = time.time(); ok, c = spec.contraction_list_spec(row, time.time() + sec, caps, True)
print('contr', ok, len(c), round(time.time() - t0, 1), spec.STATS.get('contr'))
seen = set()
for cl in sorted(row.classes(), key=lambda c: c['u']):
    if cl['u'] in seen: continue
    seen.add(cl['u'])
    t0 = time.time(); ok, X, info = spec.channel_list_spec(row, cl, time.time() + sec, caps)
    print(cl['u'], ok, None if X is None else len(X), round(time.time() - t0, 1), info)
