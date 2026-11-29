"""Independent witness search for C111(b) on N631 = SDS(63,40,12) on Z63; its one pair with K1 ∩ K2 = 0,
K1 + K2 != G: K1 = <21> (order 3), K2 = <9> (order 7); H1 = Z21, H2 = Z9, H12 = Z3. No Ma constraint applies
(n = 28 = 2^2 * 7, 2 does not divide v, v_7(n) = 1). Valid = C3/C4 demands as in claims/C111.md."""
import itertools, math, sys
v, k, lam = 63, 40, 12
s = math.isqrt(k - lam + lam * v); assert s * s == k - lam + lam * v
def valid(a):
    N = len(a); c = v // N
    if any(abs(x) > c for x in a) or sum(a) != s: return False
    if sum(x * x for x in a) != k + lam * (c - 1): return False
    t = sum(abs(x) for x in a)
    if t > k or (k - t) % 2: return False
    return all(sum(a[i] * a[(i + d) % N] for i in range(N)) == lam * c for d in range(1, N))
def contract(a, M):
    out = [0] * M
    for i, x in enumerate(a): out[i % M] += x
    return out
def triples(tot, b, cnt):
    return [t for t in itertools.product(range(-b, b + 1), repeat=cnt) if sum(t) == tot]
# valid z on Z3 (c = 21)
Z = [z for z in itertools.product(range(-21, 22), repeat=3) if valid(list(z))]
print("valid on Z3:", Z)
# valid w on Z7 (c = 9)
W = []
def dfs(pref, N, b, out):
    if len(pref) == N:
        if valid(pref): out.append(tuple(pref))
        return
    for x in range(-b, b + 1):
        pref.append(x)
        r = N - len(pref); q = k + lam * (v // N - 1) - sum(y * y for y in pref); d = s - sum(pref)
        if q >= 0 and abs(d) <= b * r and (r == 0 or d * d <= r * q): dfs(pref, N, b, out)
        pref.pop()
dfs([], 7, 9, W); print("valid on Z7:", len(W))
# Z9 lifts of each z: fibres i, i+3, i+6
Y2z = set(); n2 = 0
for z in Z:
    opts = [triples(z[i], 7, 3) for i in range(3)]
    for f0 in opts[0]:
        for f1 in opts[1]:
            for f2 in opts[2]:
                a = [0] * 9
                for j in range(3): a[0 + 3 * j], a[1 + 3 * j], a[2 + 3 * j] = f0[j], f1[j], f2[j]
                if valid(a): Y2z.add(tuple(contract(a, 3))); n2 += 1
print("valid on Z9:", n2, "their Z3 contractions:", sorted(Y2z))
# Z21 = Z3 x Z7 by CRT: x -> (x mod 3, x mod 7); fill columns j (x mod 7) with triples summing to w_j, rows sum to z
crt = {(x % 3, x % 7): x for x in range(21)}
found = None; n1 = 0
for w in W:
    for z in Z:
        if tuple(z) not in Y2z: continue
        cols = [triples(w[j], 3, 3) for j in range(7)]
        def rec(j, rows, sq, arr):
            global found, n1
            if found: return
            if j == 7:
                if list(rows) == list(z) and sq == 64:
                    a = [0] * 21
                    for jj in range(7):
                        for i in range(3): a[crt[(i, jj)]] = arr[jj][i]
                    if valid(a): found = (a, w, z); n1 += 1
                return
            for t in cols[j]:
                q = sq + sum(x * x for x in t)
                if q > 64: continue
                rec(j + 1, [rows[i] + t[i] for i in range(3)], q, arr + [t])
        rec(0, [0, 0, 0], 0, [])
        if found: break
    if found: break
print("witness on Z21:", found)
if found:
    a, w, z = found
    print("check: valid", valid(a), "Z3 contraction", contract(a, 3), "in Z9 side:", tuple(contract(a, 3)) in Y2z)
