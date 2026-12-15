"""Even branch 'noT' check (A2 of R93): T : V -> {0, +-1} with TT* = n/4. By C9 (exists_translate_fixed_of_autocorr',
n' = n/4 prime to |V|) some translate of T is fixed by M2 = {t : t in <q> mod exp V for every prime q | n/4}, so
enumerating M2-fixed T (orbit values in {0, +-1}, total support n/4) and checking TT* exactly is complete.
Control: Z_7 with n/4 = 4 must find the CW(7, 4) vectors; Z_13 with n/4 = 9 the CW(13, 9)."""
import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import factor, powers, lcm

def search(m, mods):
    n4 = m * m
    e = 1
    for x in mods: e = lcm(e, x)
    M = None
    for q in factor(n4): M = powers(q, e) if M is None else M & powers(q, e)
    V = list(itertools.product(*[range(x) for x in mods])); idx = {x: i for i, x in enumerate(V)}
    seen = set(); orb = []
    for x in V:
        if x in seen: continue
        o = sorted({tuple(t * a % mm for a, mm in zip(x, mods)) for t in M}); seen |= set(o); orb.append(o)
    found = []
    def dfs(i, rem, cur):
        if rem == 0:
            T = [0] * len(V)
            for j, val in cur:
                for x in orb[j]: T[idx[x]] = val
            ok = all(sum(T[idx[x]] * T[idx[tuple((a + b) % mm for a, b, mm in zip(x, y, mods))]] for x in V) == 0
                     for y in V[1:])
            if ok: found.append(T)
            return
        if i == len(orb): return
        dfs(i + 1, rem, cur)
        if len(orb[i]) <= rem:
            for val in (1, -1):
                dfs(i + 1, rem - len(orb[i]), cur + [(i, val)])
    dfs(0, n4, [])
    return len(M), len(orb), len(found)

for m, mods, tag in [(2, [7], 'control CW(7,4)'), (3, [13], 'control CW(13,9)'), (2, [15], 'control Z15 n/4=4'),
                     (5, [117], 'N13517'), (7, [3, 39], 'N13560'), (7, [117], 'N13561'), (5, [3, 51], 'N25163'),
                     (5, [153], 'N25164'), (7, [221], 'N55137'), (9, [221], 'N55169'), (9, [247], 'N68905')]:
    print(tag, mods, 'n/4 =', m * m, '(|M2|, orbits, T found) =', search(m, mods), flush=True)
