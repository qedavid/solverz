# Is "every fibre of pi has a t'-fixed point" (print) equivalent to Lean's
# "exists a in N: pi(a x) = pi(x), t'(a x) = a x for all x" (haphi, hat)?
# G = Z_n1 x Z_n2, K = <k0> cyclic (kernel of pi), q = |K|, t' acting on K = Z_q by mult.
# f = largest f s.t. OrbitCert holds; we test: f>=2 (t' unit mod q, no fixed nonzero point of K).
import itertools, math
def run(maxn=12):
    bad_f2 = []; ex_f1 = []
    for n1 in range(1, maxn+1):
        for n2 in range(1, maxn+1):
            if n2 % n1: continue  # invariant factor form n1 | n2
            G = [(x, y) for x in range(n1) for y in range(n2)]
            E = n2  # exponent
            mul = lambda a, g: ((a*g[0]) % n1, (a*g[1]) % n2)
            add = lambda g, h: ((g[0]+h[0]) % n1, (g[1]+h[1]) % n2)
            for k0 in G:
                K = set(); x = (0, 0)
                while True:
                    K.add(x); x = add(x, k0)
                    if x == (0, 0): break
                q = len(K)
                if q == 1: continue
                for tp in range(1, E+1):
                    Fix = [g for g in G if mul(tp, g) == g]
                    # print hypothesis: Fix + K = G
                    P = len({add(f_, kk) for f_ in Fix for kk in K}) == len(G)
                    # Lean hypothesis: exists a in [0, E): (a-1)G in K and t'aG = aG
                    L = any(all(add(mul(a, g), mul(E-1, g)) in K and mul(tp, mul(a, g)) == mul(a, g) for g in G)
                            for a in range(E))
                    nonzero_fixed_in_K = any(kk != (0, 0) and mul(tp, kk) == kk for kk in K)
                    unit_q = math.gcd(tp, q) == 1
                    if unit_q and not nonzero_fixed_in_K:
                        if P != L: bad_f2.append((n1, n2, k0, tp, P, L))
                    elif P and not L:
                        ex_f1.append((n1, n2, k0, tp))
    return bad_f2, ex_f1
b, e = run()
print("f>=2 mismatches:", len(b), b[:5])
print("P and not L, other cases (f=1 or mixed):", len(e), e[:5])
# f = 1 sub-case: t' = 1 mod q (all kernel cycles of length 1)
def f1(maxn=12):
    out = []
    for n1 in range(1, maxn+1):
        for n2 in range(1, maxn+1):
            if n2 % n1: continue
            G = [(x, y) for x in range(n1) for y in range(n2)]
            E = n2
            mul = lambda a, g: ((a*g[0]) % n1, (a*g[1]) % n2)
            add = lambda g, h: ((g[0]+h[0]) % n1, (g[1]+h[1]) % n2)
            for k0 in G:
                K = set(); x = (0, 0)
                while True:
                    K.add(x); x = add(x, k0)
                    if x == (0, 0): break
                q = len(K)
                if q == 1: continue
                for tp in range(1, E+1):
                    if any(mul(tp, kk) != kk for kk in K): continue
                    Fix = [g for g in G if mul(tp, g) == g]
                    P = len({add(f_, kk) for f_ in Fix for kk in K}) == len(G)
                    L = any(all(add(mul(a, g), mul(E-1, g)) in K and mul(tp, mul(a, g)) == mul(a, g) for g in G) for a in range(E))
                    if P and not L: out.append((n1, n2, k0, tp))
    return out
o = f1(); print("f=1 (t' = 1 on K), P and not L:", len(o), o[:6])
