"""Known-set control on the cyclic sets of F4 (sets.tsv) and F2 (sets.tsv): every quotient Z_h (h | v, gcd(h, n) = 1),
normalised D_H must be fixed by my M+ and by F2's qscan2 group."""
import sys, os, re, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mfi import mf_group
sys.path.insert(0, "problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/F2-cutsearch")
import qscan2
B = "problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/"
st = dict(sets=0, cases=0, larger=0, fail=0, f2fail=0)
for path in [B + "F4-missed/sets.tsv", B + "F2-cutsearch/sets.tsv"]:
    for l in open(path, encoding='utf-8').read().splitlines()[1:]:
        p = l.split('\t'); mm = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[(\d+)\]\)', p[1]) if len(p) > 2 else None
        if not mm: continue
        v, k, lam = int(mm[1]), int(mm[2]), int(mm[3]); n = k - lam; w = p[2]
        if len(w) != v or not set(w) <= set('+-0'): continue
        D = np.array([1 if c == '+' else -1 if c == '-' else 0 for c in w], dtype=np.int64)
        F = np.fft.fft(D); ac = np.rint(np.fft.ifft(F * np.conj(F)).real).astype(np.int64)
        if not (ac[0] == k and (ac[1:] == lam).all()): print('INVALID', p[0]); continue
        st['sets'] += 1
        for h in range(2, v + 1):
            if v % h or math.gcd(h, n) != 1: continue
            DH = np.bincount(np.arange(v) % h, weights=D, minlength=h).astype(np.int64)
            s = int(DH.sum()); sig = int((np.arange(h) * DH).sum()) % h; g = (-sig * pow(s % h, -1, h)) % h
            DN = np.roll(DH, g); assert int((np.arange(h) * DN).sum()) % h == 0
            M0, Mp, notes, opens, G = mf_group(v, k, lam, [h], cap=200_000)
            stab = {t for t in range(1, h + 1) if math.gcd(t, h) == 1 and (DN[(np.arange(h) * t) % h] == DN).all()}
            M0b, Mb, n2, o2, _ = qscan2.scan_quotient2(dict(v=v, k=k, lam=lam, n=n, f=(v,)), (h,))
            bad = sorted(set(Mp) - stab); b2 = sorted({t % h for t in Mb} - stab)
            st['cases'] += 1; st['larger'] += len(Mp) > len(M0); st['fail'] += bool(bad); st['f2fail'] += bool(b2)
            if len(Mp) > len(M0) or bad or b2:
                print(p[0], p[1], 'H=Z%d' % h, '|M0|', len(M0), '|M+|', len(Mp), '|stab|', len(stab), 'bad', bad[:4], 'F2 |M+|', len(Mb), 'F2bad', b2[:4], '; '.join(notes))
print(st)
