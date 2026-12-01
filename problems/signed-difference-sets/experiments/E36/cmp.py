"""Compare x_dds_search and brute.py outputs: per (header, N as element set) the count of D containing 0."""
import re, sys
def rust(p):
    out, h = {}, None
    for l in open(p):
        if l.startswith('#'): h = l.strip(); continue
        n = re.search(r'N=(.*?) split', l).group(1).split()
        N = frozenset(tuple(int(c) for c in x.split('.')) for x in n)
        out[(h, N)] = int(re.search(r'count=(\d+)', l).group(1))
    return out
def brute(p):
    out, h = {}, None
    for l in open(p):
        if l.startswith('#'): h = l.strip(); continue
        m = re.match(r'\(.*?\) (\[.*\]) (\d+)$', l.strip())
        N = frozenset(eval(m.group(1)))
        out[(h, N)] = int(m.group(2))
    return out
a, b = rust(sys.argv[1]), brute(sys.argv[2])
print('keys equal', set(a) == set(b), len(a), 'disagreements', sum(a[k] != b.get(k) for k in a), 'positive', sum(1 for k in a if a[k] > 0))
