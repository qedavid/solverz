import sys, re
def parse_rust(path):
    out = {}; hdr = None
    for line in open(path, encoding='utf-8'):
        if line.startswith('#'): hdr = line.split()[1:]; continue
        shape = [int(x) for x in re.search(r'\[(.*?)\]', line).group(1).split(',')]
        N = re.search(r'N=(.*?) split', line).group(1).split()
        def ix(c):
            cs = [int(t) for t in c.split('.')]; r = 0
            for m, t in zip(shape, cs): r = r * m + t
            return r
        key = (hdr[0], ' '.join(hdr[1:]), tuple(sorted(ix(c) for c in N)))
        out[key] = (int(re.search(r'split=(\d)', line).group(1)), int(re.search(r'count=(\d+)', line).group(1)))
    return out
def parse_ind(path):
    out = {}; hdr = None
    for line in open(path, encoding='utf-8'):
        if line.startswith('#'): hdr = line.split()[1:]; continue
        N = tuple(sorted(int(t) for t in re.search(r'N=(.*?) split', line).group(1).split()))
        out[(hdr[0], ' '.join(hdr[1:]), N)] = (int(re.search(r'split=(\d)', line).group(1)), int(re.search(r'count=(\d+)', line).group(1)))
    return out
a, b = parse_rust(sys.argv[1]), parse_ind(sys.argv[2])
print(len(a), len(b), 'same keys' if set(a) == set(b) else 'KEY MISMATCH')
bad = [k for k in a if k in b and a[k] != b[k]]
print('disagree', len(bad), bad[:5]); print('positive', sum(1 for k in a if a[k][1] > 0))
