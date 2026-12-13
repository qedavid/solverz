"""Lane 5: count not-settled cases with gcd(v,n)>1 where Cor 2.12 gives a nontrivial multiplier of G/U."""
import sys, math
sys.argv = [sys.argv[0], sys.argv[1]]
exec(open(__file__.replace('cor212.py', 'types.py'), encoding='utf-8').read().split('T = collections')[0])
c = 0; tot = 0
for x in ns:
    v, k, l, inv = parse(x['key'])
    n = k - l
    g = math.gcd(v, n)
    if g == 1:
        continue
    tot += 1
    ps = pf(g)
    e = reduce(lcm, inv)
    for p in ps:
        while e % p == 0:
            e //= p
    if e <= 2:
        continue
    inter = None
    for q in pf(n):
        s = subgroup(q % e, e) if q % e else {0}
        inter = s if inter is None else inter & s
    if len(inter) > 1:
        c += 1
print('gcd>1 cases', tot, 'nontrivial multiplier on G/U', c)
