"""Exhaustive search of integer a on Z_33 = Z_3 x Z_11 with a a* = 12 + 4G (n = 12 = 3*4, 3 || n; sum 12, sum of
squares 16).  Up to translation and the sign, the patterns are: A = fourteen +1, two -1 (SDS (33,16,4), Gordon: none);
B = one +2, eleven +1, one -1; C = two +2, eight +1.  B and C are searched here (+2 at position 0).
Every solution found is tested against S and against R (t = 4: t = 1 mod 3, t = 4 a square mod 11, t = 2^2)."""
import sys, time
v, TGT = 33, 4
def search(counts, negslack):
    sols = []; a = [0] * v; a[0] = 2; placed = [0]; pp = [0] * v
    def dfs(pos, counts):
        if not any(counts.values()):
            c = [sum(a[x] * a[(x + g) % v] for x in range(v)) for g in range(v)]
            if all(c[g] == TGT for g in range(1, v)): sols.append(list(a))
            return
        if sum(counts.values()) > v - pos: return
        for val in [x for x in counts if counts[x] > 0]:
            a[pos] = val; ok = True; ch = []
            for y in placed:
                d = (pos - y) % v; w = val * a[y]
                if w > 0:
                    pp[d] += w; pp[v - d] += w; ch.append((d, w))
                    if pp[d] > TGT + negslack: ok = False
            placed.append(pos)
            if ok:
                counts[val] -= 1; dfs(pos + 1, counts); counts[val] += 1
            placed.pop()
            for d, w in ch: pp[d] -= w; pp[v - d] -= w
            a[pos] = 0
        dfs(pos + 1, counts)
    dfs(1, counts)
    return sols
pat = sys.argv[1]; t0 = time.time()
sols = search({2: 1, 1: 8}, 0) if pat == 'C' else search({1: 11, -1: 1}, 6)
print(pat, 'solutions', len(sols), round(time.time() - t0), 's', flush=True)
def sl(a, j): return [a[next(x for x in range(v) if x % 3 == j and x % 11 == y)] for y in range(11)]
for a in sols:
    D = [sl(a, j) for j in range(3)]; z = [sum(d) for d in D]; u = pow(11, -1, 3)
    S_ok = all((sum(D[i][(y + g) % 11] * D[j][y] for y in range(11)) - u * z[i] * z[j]) % 3 == 0
               for i in range(3) for j in range(3) for g in range(11))
    at = [0] * v
    for x in range(v): at[4 * x % v] = a[x]
    R_ok = any(all(at[x] == a[(x - h) % v] for x in range(v)) for h in range(v))
    print(a, 'S', S_ok, 'R(t=4)', R_ok)
