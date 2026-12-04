# Independent exact check of a set: plain Python, no numpy, no code shared with join.py.
# Usage: check_set.py k lam a1,a2,... digits      (digits over prod range(a_i), lexicographic; 0 + -)
import sys, itertools
def check(k, lam, inv, s):
    els = list(itertools.product(*[range(a) for a in inv]))
    assert len(s) == len(els) and set(s) <= set('0+-')
    D = {e: (1 if c == '+' else -1) for e, c in zip(els, s) if c != '0'}
    if len(D) != k: return False, 'support %d' % len(D)
    cnt = {}
    for a, x in D.items():
        for b, y in D.items():
            d = tuple((i - j) % m for i, j, m in zip(a, b, inv))
            cnt[d] = cnt.get(d, 0) + x * y
    zero = tuple([0] * len(inv))
    bad = [e for e in els if cnt.get(e, 0) != (k if e == zero else lam)]
    return (not bad), 'bad differences %d' % len(bad)
if __name__ == '__main__':
    k, lam = int(sys.argv[1]), int(sys.argv[2]); inv = [int(x) for x in sys.argv[3].split(',')]
    print(check(k, lam, inv, sys.argv[4]))
