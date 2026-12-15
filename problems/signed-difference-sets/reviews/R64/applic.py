"""How many exists rows (v <= 520, under H) each rule actually applies to (premise met), not just 'pass'."""
import core, collections
inst = core.load_instances(); cnt = collections.Counter()
for i, row in inst.items():
    if row['status'] != 'exists': continue
    v, k, lam, fac = core.parse_key(row['key'])
    if v > 520: continue
    r = core.Row(v, k, lam, fac)
    if not r.H or not r.taus: continue
    cnt['H'] += 1
    if len(r.pu) == 1 and r.pu[0] != 2 and r.m % 2: cnt['Z2 applies (odd U one prime, m odd)'] += 1
    for tau, d in r.taus:
        if any(r.oU - sg * t == r.m for sg in (1, -1) for t in r.fibre_sums(tau, d)): cnt['M1 premise (a fibre of mass m)'] += 1; break
    for p in r.pu:
        a = core.factorize(r.m)[p]
        if sum(1 for q in r.Uq if q % p == 0) and core.min_rank([round(__import__('math').log(q, p)) for q in r.Uq if q % p == 0], a + 1):
            cnt['B applies (|U_p| >= p^(a+1))'] += 1; break
print(cnt)
