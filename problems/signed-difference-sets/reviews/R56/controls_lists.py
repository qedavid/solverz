# Step 3b: Thm 3.4's conclusion, and the normalised form the yield filter uses, on every SDS of the complete lists
# all_*.txt (allsds.rs) that meets the hypotheses (gcd(v,n) > 1, n > 0, V nontrivial).
import glob, os, math, sys, itertools
from chan import Split, weight_check, multiplier_holds, reduce
print('group | SDS (first nonzero +, gcd(v,n)>1, n>0) | with V nontrivial | (v,k,lam) seen | (chi,t) pairs | t nontrivial | violations | non-adm t failing/tested | t = 1 mod u: unit 1 found / tested')
for f in sorted(glob.glob('all_*.txt'), key=lambda s: (len(s), s)):
    inv = [int(x) for x in os.path.basename(f)[4:-4].split('x')]
    v = math.prod(inv)
    elems = list(itertools.product(*[range(a) for a in inv]))
    nset = napp = pairs = nontriv = viol = bf = bt = nf_app = nf_ok = 0
    params = set()
    for line in open(f):
        p = line.split()
        if len(p) != 3 or p[0] == 'group': continue
        k, lam = int(p[0]), int(p[1]); n = k - lam
        if n <= 0: continue
        nset += 1
        sp = Split(inv, n)
        if not sp.P or sp.V == 1: continue
        napp += 1; params.add((v, k, lam))
        D = {e: (1 if c == '+' else -1) for e, c in zip(elems, p[2]) if c != '0'}
        for c, u, ex in sp.characters():
            X = sp.channel(D, ex, u)
            if not weight_check(sp, X, u): viol += 1; print('  WEIGHT VIOLATION', inv, line.strip(), c)
            m, T = sp.admissible(u)
            for t in T:
                pairs += 1; nontriv += t % m != 1
                r = multiplier_holds(sp, X, u, t)
                if r is None:
                    viol += 1; print('  VIOLATION', inv, line.strip(), 'chi', c, 'u', u, 't', t, 'mod', m)
                elif t % u == 1:      # sharpening: the sign and the unit are 1, X^(t) = g X
                    nf_app += 1
                    if r[0] == 1 and r[1] == 0: nf_ok += 1
                    else: viol += 1; print('  UNIT VIOLATION', inv, line.strip(), 'chi', c, 't', t, r)
            Ts = set(T)
            for t in [t for t in range(2, m) if math.gcd(t, m) == 1 and t not in Ts][:3]:
                bt += 1; bf += multiplier_holds(sp, X, u, t) is None
    print(f'{inv} | {nset} | {napp} | {sorted(params)} | {pairs} | {nontriv} | {viol} | {bf}/{bt} | {nf_ok}/{nf_app}', flush=True)
