"""Table 12 (build/reach.tex): per-family sums of 'Cases settled' against Table 11, the parameter arithmetic of every
example, and each example's row in instances.csv (status, open in version 2.0 per data/cases.tsv if present)."""
import re, math, csv, collections
t = open('papers/P2/build/reach.tex', encoding='utf-8').read()
fam = None; sums = collections.Counter(); ex = []; nrows = 0
num = lambda s: int(s.replace('{,}', '')) if re.fullmatch(r'[\d{},]+', s.strip()) else None
for ln in t.split('\n'):
    m = re.search(r'textbf\{.S.ref\{([^}]+)\}', ln)
    if m: fam = m.group(1); continue
    if 'emph{In Appendix' in ln: continue
    if not ln.startswith(chr(92) + 'raggedright'): continue
    cells = [c.strip() for c in ln.replace(chr(92) + 'tabularnewline', '').split(' & ')]
    if len(cells) < 6: continue
    nrows += 1
    st = num(re.sub(r'.textsuperscript\{[^}]*\}', '', cells[2]))
    if st is not None: sums[fam] += st
    for (v, k, l, g) in re.findall(r'\$\((\d+),(-?\d+),(-?\d+)\)\$, (\$[^$]*\$)', cells[5]):
        ex.append((fam, cells[0][:60], int(v), int(k), int(l), g))
print('rows', nrows); print('settled sums by family', dict(sums), 'total', sum(sums.values()))
ZP = re.compile(r'mathbb\{Z\}_\{?(\d+)\}?(?:\^\{?(\d+)\}?)?')
inst = list(csv.DictReader(open('instances.csv', encoding='utf-8')))
bykey = {r['key']: r for r in inst}
bad = []
for fam_, crit, v, k, l, g in ex:
    mods = []
    for q, e in ZP.findall(g): mods += [int(q)] * (int(e) if e else 1)
    n = k - l; s2 = n + l * v
    ok = math.prod(mods) == v and s2 >= 0 and math.isqrt(s2) ** 2 == s2
    # invariant factor key as in instances.csv: try sorted moduli joined
    key = f"SDS({v},{k},{l},[{','.join(str(x) for x in mods)}])"
    r = bykey.get(key)
    st = r['status'] if r else 'NO ROW'
    if not ok or not r: bad.append((crit, v, k, l, mods, ok, st))
    print(f'{fam_:12} {crit[12:52]:40} ({v},{k},{l}) {mods} arith={ok} status={st} src={r["source"][:22] if r else ""}')
print('problems', bad)
