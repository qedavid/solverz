"""Rows where M1 would fire only through the m = 2 edge (fibre of mass 2 = m, mu < 2): F3's rule_M has no m >= 3 guard."""
import core, collections
inst = core.load_instances(); cnt = collections.Counter()
for i, row in inst.items():
    v, k, lam, fac = core.parse_key(row['key'])
    r = core.Row(v, k, lam, fac)
    if not r.H or r.m != 2: continue
    for tau, d in r.taus:
        for sg in (1, -1):
            mu = r.v - 2 * sg * r.s + r.lam
            for t in set(r.fibre_sums(tau, d)):
                if r.oU - sg * t == 2 and mu < 2: cnt[row['status']] += 1; print(i, row['key'], row['status'], 'tau', tau, 'mu', mu)
print(cnt)
