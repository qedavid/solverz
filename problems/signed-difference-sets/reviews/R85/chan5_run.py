import sys
sys.argv = ['x']
exec(open('chan5.py').read().split("if __name__ == '__main__':")[0])
from collections import Counter
for spec in ('9', '3x3'):
    sols, integral = run(spec, 4)
    # shapes of the non-integral ones: support size and multiset of |value|^2 in the first embedding
    shapes = Counter()
    for s in sols:
        sup = [i for i, y in enumerate(s) if y != ZERO]
        shapes[(len(sup), tuple(sorted(round(abs(emb(s[i])[0])**2, 3) for i in sup)), s in integral)] += 1
    for k, c in sorted(shapes.items()): print('   shape', k, c)
