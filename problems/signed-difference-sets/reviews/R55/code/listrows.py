"""Structure's 16 'list' rows: (1) is some exact list L(w, n), w | exp G, empty? (2) quotient MILP on G/U (U from the
round's own description; the V coordinate quotient) and on the largest coordinate quotients."""
import sys, math, json, re
sys.path.insert(0, 'ext')
import lowprio, rows, qmilp, specmilp as sm
inst = rows.instances(); res = rows.results()
out = open('../listrows.tsv', 'a')
for rid, (o, idea, r) in res['structure'].items():
    if o != 'none' or not idea.startswith('list'): continue
    I = inst[rid]; shape = list(I['shape']); n = I['k'] - I['lam']; e = math.lcm(*shape)
    how = r.get('how tested', '')
    U = [int(x) for x in re.search(r'U = \[([\d, ]+)\]', how).group(1).split(',')]
    nU = math.prod(U)
    empty = [w for w in range(2, e + 1) if e % w == 0 and not sm.alist(w, n)]
    # V-quotient: kill the U part (U order coprime to V order in these rows? use gcd per coordinate)
    d = []
    for m in shape:
        g = math.gcd(m, nU)
        while math.gcd(m // g, nU) > 1: g *= math.gcd(m // g, nU)
        d.append(m // g)
    vq = qmilp.solve_quotient(shape, I['k'], I['lam'], d, cap=120) if 1 < math.prod(d) < I['v'] else ('n/a', {})
    line = '\t'.join([rid, I['key'], 'U=%s' % U, 'empty lists w=%s' % empty, 'V-quotient d=%s: %s %s' % (d, vq[0], json.dumps(vq[1]))])
    out.write(line + '\n'); out.flush(); print(line, flush=True)
