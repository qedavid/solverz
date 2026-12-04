# N12632 / N12633 ((225,169,69) on [5,45], [15,15]): p = 5, m = 2, Delta = 3V - 2[0] = (1, 3^8) (C54, rigid).
# Channels Y_L (Y Y* = 4 over Z[zeta_5] on V = Z_9 or Z_3^2) from chan5.py's exhaustive list, times the 10 units.
# Line sums F_L(j,x) = Delta(x) + Tr(zeta^-j Y_L(x)) must lie in [-5,5]. For each surviving channel: its sign
# (sum Y = 2*eps*zeta^a) and its contribution mod 5 at x0 = 0 (Tr(zeta^-j y) mod 5 does not depend on j).
# Then: is there a choice of 6 channels with P positive, P = 3 (s/p = 25 = m(2P-6) mod 5) and
# Delta(x0) + sum of contributions = 0 mod 5 (needed for 5 D(u,x0) in {-5,0,5})?
import sys
sys.argv = ['x']
exec(open('chan5.py').read().split("if __name__ == '__main__':")[0])
def tr(a):  # trace Q(zeta5)/Q of a (basis 1..z^3): Tr(1)=4, Tr(z^i)=-1
    return 4*a[0] - a[1] - a[2] - a[3]
def zpow(j):
    c = [0]*5; c[j % 5] = 1; return canon(c)
for spec in ('9', '3x3'):
    sols, integral = run(spec, 4)
    els, addg = group(spec); h = len(els)
    allY = {tuple(mul(u, y) for y in s) for s in sols for u in UNITS}
    Delta = [1] + [3]*(h-1)
    feas = []
    for Y in allY:
        ok = all(abs(Delta[x] + tr(mul(zpow(-j), Y[x]))) <= 5 for x in range(h) for j in range(5))
        if not ok: continue
        S = ZERO
        for y in Y: S = add(S, y)
        sign = None
        for u in UNITS:
            if mul(u, (2, 0, 0, 0)) == S: sign = 1 if u in UNITS[0::2] else -1
        r0 = tr(Y[0]) % 5
        kind = 'spike' if sum(1 for y in Y if y != ZERO) == 1 else 'phi'
        feas.append((sign, r0, kind, Y[0] != ZERO))
    from collections import Counter
    print(spec, 'channels', len(allY), 'feasible under the column bound', len(feas), Counter((f[0], f[1], f[2], f[3]) for f in feas))
    # DP over 6 directions: states (P, residue at x0)
    opts = {(f[0], f[1]) for f in feas}
    st = {(0, Delta[0] % 5)}
    for _ in range(6):
        st = {(P + (1 if sg == 1 else 0), (r + r0) % 5) for (P, r) in st for (sg, r0) in opts}
    print('  reachable (P, residue at x0):', sorted(st), ' needed: (3, 0) ->', (3, 0) in st)
