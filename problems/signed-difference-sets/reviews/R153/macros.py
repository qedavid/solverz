"""Parse newcommand / def macros from papers/P2/build/*.tex; print requested ones (regex args)."""
import re, sys, glob, os
B = chr(92)
BR = '(?:[^{}]|[{][^{}]*[}])*'
P1 = re.compile('[' + B + B + '](?:newcommand|renewcommand|providecommand)[{]?[' + B + B + ']([A-Za-z]+)[}]?[{](' + BR + ')[}]')
P2 = re.compile('[' + B + B + ']def[' + B + B + ']([A-Za-z]+)[{](' + BR + ')[}]')
vals = {}
for f in glob.glob('papers/P2/build/*.tex'):
    t = open(f, encoding='utf-8').read()
    for P in (P1, P2):
        for m in P.finditer(t):
            vals.setdefault(m.group(1), (m.group(2), os.path.basename(f)))
for pat in sys.argv[1:]:
    for k in sorted(vals):
        if re.fullmatch(pat, k):
            print(f'{k}={vals[k][0]} [{vals[k][1]}]')
