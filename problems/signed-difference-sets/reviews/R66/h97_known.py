"""(3) controls on known sets: verify SDS exactly; W2 hyps -> C9 translate fixed by 2 (signed), S + S^(-1) = 1 + G;
PZ planar -> zero set is a (v, d, 1) difference set; hypothesis-necessity controls (sets that would be wrongly killed)."""
import glob, math, os, re, sys
from h97_rules import *

DIRS = [WT + "/objects", r"problems/signed-difference-sets/objects"]
HDR = re.compile(r"((?:C\d+x)*C\d+) \((-?\d+),(-?\d+),(-?\d+)\)")


def load(path):
    with open(path, encoding="utf-8") as f:
        lines = [ln.split() for ln in f.read().splitlines() if ln.strip()]
    m = HDR.match(" ".join(lines[0][:2]))
    if not m:
        return None
    shape = tuple(int(x) for x in m[1].replace("C", "").split("x"))
    v, k, lam = int(m[2]), int(m[3]), int(m[4])
    D = {}
    for ln in lines[1:]:
        x = tuple(int(c) % s for c, s in zip(ln[:-1], shape))
        D[x] = 1 if ln[-1] == "+" else -1
    return shape, v, k, lam, D


def add(a, b, shape):
    return tuple((x + y) % s for x, y, s in zip(a, b, shape))


def neg(a, shape):
    return tuple((-x) % s for x, s in zip(a, shape))


def mul(t, a, shape):
    return tuple((t * x) % s for x, s in zip(a, shape))


def autocorr(D, shape):
    ac = {}
    items = list(D.items())
    for x, a in items:
        for y, b in items:
            g = add(y, neg(x, shape), shape)
            ac[g] = ac.get(g, 0) + a * b
    return ac


def is_sds(D, shape, k, lam):
    v = math.prod(shape)
    if len(D) != k:
        return False
    ac = autocorr(D, shape)
    zero = tuple(0 for _ in shape)
    if ac.get(zero, 0) != k:
        return False
    nz = [g for g in ac if g != zero]
    # every nonzero g must have value lam (missing = 0)
    if lam != 0 and len(nz) != v - 1:
        return False
    return all(ac[g] == lam for g in nz)


def c9_translate(D, shape):
    v = math.prod(shape)
    s = sum(D.values())
    alpha = pow(s % v, -1, v)
    cen = tuple(0 for _ in shape)
    for x, a in D.items():
        cen = add(cen, mul(a % v, x, shape), shape)
    c = mul(alpha, cen, shape)
    # D'(x) = D(x + c): support of D' is {y - c}
    return {add(y, neg(c, shape), shape): a for y, a in D.items()}


def main():
    seen = set()
    stats = dict(files=0, sds_ok=0, sds_bad=0, w2=0, w2_fixed=0, w2_ident=0, pz=0, pz_planar=0)
    for d in DIRS:
        for p in sorted(glob.glob(d + "/O*.txt")):
            name = os.path.basename(p)
            r = load(p)
            if r is None:
                continue
            shape, v, k, lam, D = r
            tag = (name, shape, v, k, lam, tuple(sorted(D.items())))
            if tag in seen:
                continue
            seen.add(tag)
            stats["files"] += 1
            n = k - lam
            hw, why = w2_hyp(v, n, shape)
            pzp = pz_planar(v, k, lam)
            needs_check = hw or pzp or (v % 2 == 1 and n % 4 == 2)
            if not needs_check:
                continue
            ok = is_sds(D, shape, k, lam)
            stats["sds_ok" if ok else "sds_bad"] += 1
            if not ok:
                print("NOT AN SDS", name, shape, (v, k, lam))
                continue
            if hw:
                stats["w2"] += 1
                Dp = c9_translate(D, shape)
                fixed = all(Dp.get(mul(2, x, shape), 0) == a for x, a in Dp.items()) and len(Dp) == len({mul(2, x, shape) for x in Dp})
                zero = tuple(0 for _ in shape)
                S = set(Dp)
                ident = all(((x in S) + (neg(x, shape) in S)) % 2 == (0 if x == zero else 1)
                            for x in __import__("itertools").product(*[range(m) for m in shape]))
                stats["w2_fixed"] += fixed
                stats["w2_ident"] += ident
                print("W2", name, shape, (v, k, lam), "C9 translate fixed by 2:", fixed, "S+S^-1=1+G:", ident)
            elif v % 2 == 1 and n % 4 == 2:
                print("NECESSITY (v odd, n=2 mod 4, hyp fails):", name, shape, (v, k, lam), why,
                      "k in {(v±1)/2}:", k in ((v - 1) // 2, (v + 1) // 2))
            if pzp:
                stats["pz"] += 1
                import itertools
                Z = [x for x in itertools.product(*[range(m) for m in shape]) if x not in D]
                acz = autocorr({z: 1 for z in Z}, shape)
                zero = tuple(0 for _ in shape)
                planar = all(acz.get(g, 0) == 1 for g in itertools.product(*[range(m) for m in shape]) if g != zero)
                stats["pz_planar"] += planar
                print("PZ", name, shape, (v, k, lam), "|Z| =", len(Z), "Z planar:", planar)
    print(stats)


if __name__ == "__main__":
    main()
