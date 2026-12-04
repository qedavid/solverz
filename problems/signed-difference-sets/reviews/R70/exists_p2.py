"""Control: every `exists` row of instances.csv with 4 | n; for p = 2 and every cyclic quotient Z_N of G,
N = 2 r d (r a power of 2, d odd, 2^i = -1 mod d), the C38 data on H' = Z_{N/2} (c = v/N, Q, t, s' integral?) and,
when M > 1 and |H'| >= 2, an own search (h6search) for a vector with the residue: it must find one (else the rule
would kill an existing row). Own code."""
import csv, math, re, sys
from h6search import search
from objects_p2 import isprime, selfconj, vp

def main(wt, out):
    lines, stats = [], dict(rows=0, cases=0, searched=0, found=0, capped=0, viol=0, m3=0)
    with open(wt + "/instances.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["status"] != "exists":
                continue
            m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", row["key"])
            v, k, lam = int(m[1]), int(m[2]), int(m[3]); ms = [int(x) for x in m[4].split(",")]
            n = k - lam
            if n <= 0 or n % 4:
                continue
            stats["rows"] += 1
            s2 = k + lam * (v - 1); s = math.isqrt(s2)
            expo = math.lcm(*ms)
            for j in range(1, vp(expo, 2) + 1):
                for d in range(1, expo + 1, 2):
                    if expo % (2 ** j * d) or not (d == 1 or selfconj(2, d)):
                        continue
                    N = 2 ** j * d; Hp = N // 2; c = v // N; f = 2 * c
                    stats["cases"] += 1
                    QW, tW = k + lam * (f - 1), lam * f
                    integral = s * s == s2 and QW % 4 == 0 and tW % 4 == 0 and s % 2 == 0
                    if not integral:
                        stats["viol"] += 1
                        lines.append(f"VIOL nonintegral {row['id']} N={N}")
                        continue
                    M = math.prod(q ** (vp(n, q) // 2) for q in range(3, n + 1) if isprime(q) and n % q == 0
                                  and vp(n, q) >= 2 and Hp % q and selfconj(q, Hp))
                    if M % 3 == 0:
                        stats["m3"] += 1
                    if M == 1 or Hp < 2:
                        continue
                    stats["searched"] += 1
                    try:
                        cnt, nodes, found = search([Hp], c, QW // 4, tW // 4, s // 2, k // 2, M, cap=2 * 10**6, keep=1)
                    except RuntimeError:
                        stats["capped"] += 1
                        lines.append(f"CAP {row['id']} {row['key']} N={N} H'=Z{Hp} c={c} M={M}")
                        continue
                    lines.append(f"SEARCH {row['id']} {row['key']} N={N} H'=Z{Hp} c={c} Q={QW//4} t={tW//4} s'={s//2} M={M} vectors={cnt} nodes={nodes} first={found[:1]}")
                    if cnt:
                        stats["found"] += 1
                    else:
                        stats["viol"] += 1
                        lines.append("VIOL: an exists row killed")
    lines.append(str(stats))
    open(out, "w").write("\n".join(lines) + "\n")
    print(stats)

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
