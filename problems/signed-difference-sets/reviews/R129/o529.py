import itertools, sys
path = sys.argv[1]
lines = open(path).read().split('\n')
hdr = lines[0]; print('header:', hdr)
M = (3, 3, 6, 6)
D = {}
for ln in lines[1:]:
    if not ln.strip(): continue
    *xs, s = ln.split()
    x = tuple(int(a) for a in xs)
    assert len(x) == 4 and all(0 <= x[i] < M[i] for i in range(4)), ln
    assert x not in D, ('dup', x)
    D[x] = 1 if s == '+' else -1 if s == '-' else None
    assert D[x] is not None
print('k =', len(D), 'minus =', [x for x, s in D.items() if s < 0])
G = list(itertools.product(*[range(m) for m in M]))
add = lambda a, b: tuple((a[i] + b[i]) % M[i] for i in range(4))
vals = {}
for g in G:
    if g == (0, 0, 0, 0): continue
    v = sum(s * D.get(add(x, g), 0) for x, s in D.items())
    vals[v] = vals.get(v, 0) + 1
print('signed counts over g != 0:', vals)
# group ring check: k - lam = n, sum D = s with s^2 = k + lam (v-1)
sD = sum(D.values()); print('sum D =', sD, 's^2 =', sD*sD, 'k+lam(v-1) =', 137 + 56*323)
# cross-check Lean bitmask under mixed-radix orders
plus = 0x6cffe4c09a8152304fb8ab030c8063501ab9192ff9b498616a8e88b241e5023013c526a314a528454
minus = 0x1
for name, idx in [('first-major', lambda x: ((x[0]*3 + x[1])*6 + x[2])*6 + x[3]),
                  ('last-major', lambda x: ((x[3]*6 + x[2])*3 + x[1])*3 + x[0])]:
    P = sum(1 << idx(x) for x, s in D.items() if s > 0)
    Mn = sum(1 << idx(x) for x, s in D.items() if s < 0)
    print(name, 'plus matches' if P == plus else 'plus differs', 'minus matches' if Mn == minus else 'minus differs')
