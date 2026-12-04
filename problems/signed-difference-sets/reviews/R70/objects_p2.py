"""Control: on every known set in objects/, for p = 2 and every surjection G -> Z_N, N = 2 r d
(r a power of 2, d odd with 2^i = -1 mod d, K = Z_d cyclic), the C38 data on H' = Z_{N/2}:
W = coset sums (fibres 2c), checks the C3 identities, 2 | W (Ma, b >= 1 needs 4 | n), and Z = W/2
constant mod M = prod q^j (q odd prime, q^2j | n, q !| N/2, q self-conjugate mod N/2).
Own code. Also runs h6search on the row's data (|H'| <= 10) and checks the true Z is among the vectors."""
import glob, math, os, re, sys, itertools
from h6search import search

def isprime(q):
    return q > 1 and all(q % a for a in range(2, int(q ** .5) + 1))

def selfconj(q, m):
    if m <= 2:
        return 1
    if math.gcd(q, m) != 1:
        return None
    x = q % m
    for i in range(1, 2 * m + 2):
        if (x + 1) % m == 0:
            return i
        x = x * q % m
    return None

def vp(n, q):
    e = 0
    while n % q == 0:
        n //= q; e += 1
    return e

def parse(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    m = re.match(r"(\S+) \((\d+),(\d+),(-?\d+)\)", lines[0])
    ms = [int(x[1:]) for x in m[1].split("x")]
    v, k, lam = int(m[2]), int(m[3]), int(m[4])
    D = {}
    for ln in lines[1:]:
        ln = ln.strip()
        if not ln:
            continue
        *xs, sg = ln.split()
        D[tuple(int(a) for a in xs)] = 1 if sg == "+" else -1
    return ms, v, k, lam, D

CACHE = {}

def main(objdir, out):
    stats = dict(objs=0, quot=0, viol=0, m3=0, m3_hp2=0, searched=0)
    lines = []
    for path in sorted(glob.glob(os.path.join(objdir, "*.txt")), key=lambda s: int(re.findall(r"\d+", os.path.basename(s))[0])):
        ms, v, k, lam, D = parse(path)
        assert math.prod(ms) == v and len(D) == k
        n = k - lam
        s2 = k + lam * (v - 1)
        s = sum(D.values())
        assert s * s == s2
        if n <= 0 or n % 4:
            continue
        stats["objs"] += 1
        expo = math.lcm(*ms)
        Ns = set()
        for j in range(1, vp(expo, 2) + 1):
            for d in range(1, expo + 1, 2):
                if expo % d == 0 and (d == 1 or selfconj(2, d)):
                    Ns.add((2 ** j) * d)
        for N in sorted(Ns):
            choices = [[a for a in range(N) if (m * a) % N == 0] for m in ms]
            if math.prod(len(cc) for cc in choices) > 200000:
                lines.append(f"SKIP {os.path.basename(path)} N={N} too many homs")
                continue
            seen = set()
            Hp = N // 2
            c = v // N
            Ms = [q ** (vp(n, q) // 2) for q in range(3, n + 1) if isprime(q) and n % q == 0 and vp(n, q) >= 2
                  and Hp % q != 0 and selfconj(q, Hp)]
            M = math.prod(Ms)
            for a in itertools.product(*choices):
                if math.gcd(N, *a) != 1:
                    continue
                W = [0] * Hp
                for x, sg in D.items():
                    W[sum(ai * xi for ai, xi in zip(a, x)) % Hp] += sg
                key = tuple(sorted(W))
                # dedupe on the fibre partition is costly; dedupe on W up to the hom's image labels
                kern = tuple(sorted(tuple(sum(ai * xi for ai, xi in zip(a, x)) % N for x in [tuple(1 if t == i else 0 for t in range(len(ms))) for i in range(len(ms))])))
                if (key, M) in seen:
                    continue
                seen.add((key, M))
                stats["quot"] += 1
                f = 2 * c
                ok = sum(w * w for w in W) == k + lam * (f - 1) and abs(sum(W)) == abs(s) and all(
                    sum(W[y] * W[(y + g) % Hp] for y in range(Hp)) == lam * f for g in range(1, Hp))
                ok2 = all(w % 2 == 0 for w in W)
                Z = [w // 2 for w in W]
                ok3 = M == 1 or all((z - Z[0]) % M == 0 for z in Z)
                ok4 = all(abs(z) <= c for z in Z) and sum(abs(z) for z in Z) <= k // 2
                if not (ok and ok2 and ok3 and ok4):
                    stats["viol"] += 1
                    lines.append(f"VIOL {os.path.basename(path)} N={N} a={a} W={W} M={M} {ok} {ok2} {ok3} {ok4}")
                if M % 3 == 0:
                    stats["m3"] += 1
                    if Hp >= 2:
                        stats["m3_hp2"] += 1
                if M > 1 and 2 <= Hp <= 10 and ok2:
                    Q = (k + lam * (f - 1)) // 4; t = lam * f // 4; s1 = abs(s) // 2
                    keyS = (Hp, c, Q, t, s1, k // 2, M)
                    if keyS not in CACHE:
                        CACHE[keyS] = search([Hp], c, Q, t, s1, k // 2, M, cap=5 * 10**6, keep=10**6)
                    cnt, nodes, found = CACHE[keyS]
                    stats["searched"] += 1
                    inside = Z in found
                    lines.append(f"SEARCH {os.path.basename(path)} {ms} ({v},{k},{lam}) N={N} H'=Z{Hp} c={c} M={M} Z={Z} vectors={cnt} nodes={nodes} trueZ_found={inside}")
                    if cnt == 0 or not inside:
                        stats["viol"] += 1
                        lines.append("VIOL search misses the true Z")
    lines.append(str(stats))
    open(out, "w").write("\n".join(lines) + "\n")
    print(stats)

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
