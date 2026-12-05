"""T1 on stored sets: every line channel X_L must be semi-invariant (centre h, unit eta) under u0 in T; elements outside T
are reported too (they need not hold).  Also checks X_L X_L* = n exactly and F1 (X_L = X_0 mod 1 - zeta)."""
import sys, re, math, itertools
from zp import *
ROOT = __import__('pathlib').Path(__file__).parents[3]
def load(oid):
    lines = open(ROOT / 'objects' / f'{oid}.txt').read().split('\n')
    fac = [int(x) for x in lines[0].split()[0].replace('C', '').split('x')]
    v, k, lam = (int(x) for x in re.findall(r'-?\d+', lines[0].split()[1]))
    D = {}
    for ln in lines[1:]:
        t = ln.split()
        if t: D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == '+' else -1
    return fac, (v, k, lam), D
def factor(n):
    out = []; d = 2
    while d * d <= n:
        if n % d == 0: out.append(d)
        while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def split(fac, p):
    pidx = [i for i, m in enumerate(fac) if m % p == 0]; assert len(pidx) == 2
    Vf = [m // p if m % p == 0 else m for m in fac]
    return pidx, Vf
def chans(fac, D, p):
    pidx, Vf = split(fac, p)
    dirs = [(1, c) for c in range(p)] + [(0, 1)]
    X = {}; X0 = {}
    for g, s in D.items():
        u = tuple(g[i] % p for i in pidx); x = tuple(g[i] % Vf[i] for i in range(len(fac)))
        X0[x] = X0.get(x, 0) + s
        for L in dirs:
            j = (L[0] * u[0] + L[1] * u[1]) % p
            a = X.setdefault(L, {}).setdefault(x, [0] * p); a[j] += s
    return Vf, dirs, X, X0
def semi(Xd, Vf, u, p):
    """Is there h, eta with X(h + u(x - h)) = eta X(x) for all x?"""
    pts = list(itertools.product(*[range(m) for m in Vf]))
    C = {x: canon(tuple(a)) for x, a in Xd.items()}
    zero = tuple([0] * p)
    for h in pts:
        for s in (1, -1):
            for j in range(p):
                ok = True
                for x in pts:
                    y = tuple((hh + u * (xx - hh)) % m for xx, hh, m in zip(x, h, Vf))
                    a = C.get(x, zero); b = C.get(y, zero)
                    if b != canon(tuple(s * t for t in shift(a, j, p))): ok = False; break
                if ok: return (h, s, j)
    return None
def _main():
    pass
if __name__ == "__main__":
  oid, p = sys.argv[1], int(sys.argv[2])
  fac, (v, k, lam), D = load(oid); n = k - lam; n1 = n // (p * p)
  Vf, dirs, X, X0 = chans(fac, D, p)
  Vf = [m for m in Vf]; e = math.lcm(*Vf)
  T = tgroup(p, e, factor(n1)); u0 = next(u for u in T if len(powers(u, e)) == len(T))
  units = [u for u in range(1, e) if math.gcd(u, e) == 1]
  print(oid, (v, k, lam), 'p', p, 'V', Vf, "n'", n1, '|T|', len(T), 'T', sorted(T), 'sc', selfconj(p, e))
  for L in dirs:
      Xd = X[L]
      Y = {sum(c * w for c, w in zip(x, [1])) if len(Vf) == 1 else x: a for x, a in Xd.items()}
      ok_eq = is_scalar({x[0]: a for x, a in Xd.items()}, Vf[0], p, n) if len(Vf) == 1 else None
      f1 = all((sum(a) - X0.get(x, 0)) % p == 0 for x, a in Xd.items())
      holds = [u for u in units if semi(Xd, Vf, u, p)]
      print(' L', L, 'XX*=n', ok_eq, 'F1', f1, 'T-semi', semi(Xd, Vf, u0, p) is not None,
            'all units u with semi-invariance:', holds)
