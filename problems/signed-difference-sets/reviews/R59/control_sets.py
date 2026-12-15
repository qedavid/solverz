"""Control on known sets (objects/): for every valid object with gcd(v,n)=1 and every componentwise quotient H with
gcd(|H|,n)=1, the normalised coset sums D_H must be fixed by every t in my M+_H (mfi.mf_group), and (optionally) by
F2's group (qscan2.scan_quotient2, the code under test).  Teeth: also reports how often the full unit group would fail.
Usage: python control_sets.py out.tsv [F2]"""
import sys, os, re, glob, math, itertools
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mfi import mf_group, closure, factor
OBJ = "problems/signed-difference-sets/objects/"
useF2 = len(sys.argv) > 2
if useF2:
    sys.path.insert(0, "problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/F2-cutsearch")
    import qscan2
out = open(sys.argv[1], 'w'); stat = dict(objs=0, valid=0, cases=0, larger=0, fail=0, f2larger=0, f2fail=0, f2diff=0, allunits_fail=0)
for fn in sorted(glob.glob(OBJ + "O*.txt"), key=lambda s: int(re.search(r'O(\d+)', s)[1])):
    L = open(fn).read().split('\n'); hdr = L[0]
    m = re.match(r'(\S+)\s+\((\d+),(\d+),(-?\d+)\)', hdr)
    if not m: continue
    f = [int(x) for x in m[1].replace('C', '').split('x')]; v, k, lam = int(m[2]), int(m[3]), int(m[4]); n = k - lam
    stat['objs'] += 1
    if math.prod(f) != v or math.gcd(v, n) != 1 or n <= 0: continue
    D = np.zeros(f, dtype=np.int64)
    for l in L[1:]:
        p = l.split()
        if not p: continue
        D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == '+' else -1
    F = np.fft.fftn(D); ac = np.rint(np.fft.ifftn(F * np.conj(F)).real).astype(np.int64).ravel()
    if not (ac[0] == k and (ac[1:] == lam).all() and np.count_nonzero(D) == k): out.write(f"{fn[-9:]}\tINVALID\n"); continue
    stat['valid'] += 1
    for hs in itertools.product(*[[d for d in range(1, a + 1) if a % d == 0] for a in f]):
        vH = math.prod(hs)
        if vH == 1 or math.gcd(vH, n) != 1: continue
        fH = tuple(h for h in hs if h > 1); axes = [i for i, h in enumerate(hs) if h > 1]
        DH = np.zeros(fH, dtype=np.int64)
        for x in zip(*np.nonzero(D)):
            DH[tuple(x[i] % hs[i] for i in axes)] += D[x]
        s = int(DH.sum()); co = np.array(list(itertools.product(*[range(h) for h in fH])))
        sig = (co * DH.ravel()[:, None]).sum(0)
        g = [(-int(sig[j]) * pow(s % fH[j], -1, fH[j])) % fH[j] for j in range(len(fH))]
        DN = np.roll(DH, g, axis=tuple(range(len(fH))))          # translate by g: sigma(DN) = sigma + s g = 0
        assert all(int((co * DN.ravel()[:, None]).sum(0)[j]) % fH[j] == 0 for j in range(len(fH)))
        M0, Mp, notes, opens, G = mf_group(v, k, lam, list(fH), cap=200_000)
        ex = G.ex; flat = DN.ravel()
        def fixed(t): return bool((flat[G.perm(t)] == flat).all())     # D^(t)(t x) = D(x)
        stab = {t for t in range(1, ex + 1) if math.gcd(t, ex) == 1 and fixed(t)}
        stat['cases'] += 1; stat['larger'] += len(Mp) > len(M0)
        bad = [t for t in Mp if t % ex not in stab]; stat['fail'] += bool(bad)
        stat['allunits_fail'] += len(stab) < sum(1 for t in range(1, ex + 1) if math.gcd(t, ex) == 1)
        f2 = ''
        if useF2:
            M0b, Mb, n2, o2, _ = qscan2.scan_quotient2(dict(v=v, k=k, lam=lam, n=n, f=tuple(f)), fH)
            b2 = [t for t in Mb if t % ex not in stab]; stat['f2fail'] += bool(b2); stat['f2larger'] += len(Mb) > len(M0b)
            stat['f2diff'] += set(Mb) != set(Mp); f2 = f"F2|M+|={len(Mb)} F2bad={b2[:5]} F2notes={'; '.join(n2)}"
        if len(Mp) > len(M0) or bad or (useF2 and (len(Mb) > len(M0) or b2)):
            out.write(f"{fn[-9:]}\t{hdr}\tH={list(fH)}\t|M0|={len(M0)}\t|M+|={len(Mp)}\t|stab|={len(stab)}\tbad={bad[:5]}\t{'; '.join(notes)}\t{f2}\n"); out.flush()
out.write(f"#STATS {stat}\n")
print(stat)
