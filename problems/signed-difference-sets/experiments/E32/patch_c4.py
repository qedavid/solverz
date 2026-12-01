"""One-off patch (kept as a record): add k to the file header and the C4 test (sum |c| <= k) at the leaves."""
s = open('gen5.py', encoding='utf-8').read()
a = "{D['Q']} {D['lamU']}\\n\")"
assert a in s
s = s.replace(a, "{D['Q']} {D['lamU']} {D['k']}\\n\")")
a = "    if any(abs(t) > D['box'] for t in b): return False\n"
assert a in s
s = s.replace(a, a + "    if sum(wi * abs(t) for wi, t in zip(D['w'], b)) > D['k']: return False      # C4: sum |c| <= k\n")
open('gen5.py', 'w', encoding='utf-8', newline='\n').write(s)
p = open('Lat5/Program.cs', encoding='utf-8').read()
a = "static long s, size, n, box, bigQ, lamU, K;"; assert a in p
p = p.replace(a, "static long s, size, n, box, bigQ, lamU, K, kSupport;")
a = "bigQ = Next(); lamU = Next();"; assert a in p
p = p.replace(a, "bigQ = Next(); lamU = Next(); kSupport = Next();")
a = "            long sa = 0, qa = 0;\n"; assert a in p
p = p.replace(a, "            long sa = 0, qa = 0, ka = 0;\n")
a = "sa += w[c] * b[c]; qa += w[c] * b[c] * b[c]; }\n            if (sa != s || qa != bigQ) return;\n"; assert a in p
p = p.replace(a, "sa += w[c] * b[c]; qa += w[c] * b[c] * b[c]; ka += w[c] * Math.Abs(b[c]); }\n            if (sa != s || qa != bigQ) return;\n"
              "            if (ka > kSupport) { absCut++; return; }                         // C4: the coset sums have sum |c| <= k\n")
a = "static long closedLattices, closedNodes, totalNodes, leafPts, boxPts, branchNodes, lllCalls;"; assert a in p
p = p.replace(a, "static long closedLattices, closedNodes, totalNodes, leafPts, boxPts, branchNodes, lllCalls, absCut;")
a = "sols={sols.Count} maxdepth"; assert a in p
p = p.replace(a, "sols={sols.Count} abscut={absCut} maxdepth")
open('Lat5/Program.cs', 'w', encoding='utf-8', newline='\n').write(p)
r = open('run5.py', encoding='utf-8').read()
a = "boxpts={kv['boxpts']} sols={kv['sols']}"; assert a in r
r = r.replace(a, "boxpts={kv['boxpts']} abscut={kv['abscut']} sols={kv['sols']}")
open('run5.py', 'w', encoding='utf-8', newline='\n').write(r)
print('patched')
