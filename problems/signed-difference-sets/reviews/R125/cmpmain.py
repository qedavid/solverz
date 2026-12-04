import sys, re
from collections import Counter
sys.argv = ['', '../../experiments/E36/dds_15_6_7.txt', 'main_ind.txt']
# E36's file has no '#' headers: add a pseudo header per line
lines = []
for l in open(sys.argv[1], encoding='utf-8'):
    shape = re.search(r'\[(.*?)\]', l).group(1).replace(' ', '')
    lines.append(f"# {shape} 15 6 7\n"); lines.append(l)
open('e36_hdr.txt', 'w', encoding='utf-8').writelines(lines)
exec(open('cmpctl.py').read().split("a, b = parse_rust")[0])
a, b = parse_rust('e36_hdr.txt'), parse_ind(sys.argv[2])
print(len(a), len(b), 'same keys' if set(a) == set(b) else 'KEY MISMATCH')
print('disagree', sum(1 for k in a if k in b and a[k] != b[k]))
print('nonzero E36', sum(1 for k in a if a[k][1]), 'nonzero ind', sum(1 for k in b if b[k][1]))
per = Counter(); sp = Counter()
for k, (s, c) in b.items(): per[k[0]] += 1; sp[k[0]] += s
print({g: f"{sp[g]}/{per[g]}" for g in per}, 'total', sum(per.values()), 'split', sum(sp.values()))
