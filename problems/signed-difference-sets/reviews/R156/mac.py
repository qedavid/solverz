"""Look up macro values defined in papers/P2/build/*.tex. Usage: mac.py name [name...]  (no backslash)"""
import sys, glob
BS = chr(92)
B = '../../../papers/P2/build/'
defs = {}
for f in sorted(glob.glob(B + '*.tex')):
    if any(k in f for k in ('changed', 'P2-intro')): continue
    for line in open(f, encoding='utf-8'):
        for kw in ('newcommand', 'providecommand', 'def'):
            pre = BS + kw + '{' + BS
            if line.startswith(pre):
                rest = line[len(pre):]
                name = rest.split('}', 1)[0]
                defs.setdefault(name, []).append((f.split('/')[-1].split(BS)[-1], rest[len(name)+1:].strip()[:120]))
for n in sys.argv[1:]:
    print(n, defs.get(n, 'UNDEFINED in build'))
