"""Lean row theorems for integer channels (B2/B3 of R78, `IntegerChannel.lean`): open rows on a
cyclic group ZMod m, m = p w, p an odd prime with gcd(p, w) = 1, gcd(p - 1, 2w) = 2, p | n and
n / p = 3 mod 4 (n = k - lambda), every prime of n inert enough (t = 1 mod w, t a primitive root
mod p, a power of every prime r | n, r != p, mod m); the levels' signs are forced by the classes of
4-torsion (`sign_pos`) and the sign/subset checks, and the count gives n <= 4w; the row has n > 4w.
The certificate is (n, p, w, t, kappa, b0, R, L, Vs); `not_hasSDS_of_channelRow` closes the row by
`decide +kernel`.

`channelrows.py write <ids> <folder> <part>`: rows `ids` (comma-separated) into
lean/SignedDifferenceSets/<folder>/Part<NN>.lean (never overwrites), settle lines on stdout.
`channelrows.py scan`: every open row the rule decides (id, m, n, p, w, t).
Standard library only; Lean rechecks everything.
"""
import csv
import re
import sys
from itertools import combinations
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OPEN = "open"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def is_primitive_root(t, p):
    return all(pow(t, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and is_prime(q))


def certificate(key):
    """(m, k, lam, n, p, w, t, kappa, b0, R, L, Vs) for a cyclic row the rule decides, else None."""
    mt = KEY.fullmatch(key)
    k, lam, ms = int(mt[2]), int(mt[3]), [int(x) for x in mt[4].split(",")]
    n = k - lam
    if len(ms) != 1 or n <= 0:
        return None
    m = ms[0]
    for p in range(3, m):
        if not is_prime(p) or m % p or (m // p) % p == 0 or n % p or 4 * (m // p) >= n:
            continue
        w = m // p
        for t in (x for x in range(m) if x % w == 1 % w and x % p and is_primitive_root(x % p, p)):
            R = []
            for r in (r for r in range(2, n + 1) if n % r == 0 and is_prime(r)):
                if r == p:
                    R.append((p, 1, 0))
                    continue
                e = next((e for e in range(m) if pow(r, e, m) == t), None)
                if m % r == 0 or e is None:
                    break
                R.append((r, 0, e))
            else:
                kappa = next(x for x in range(m) if x % p == 1 and x % w == 0)
                b0 = next(b for b in range(m) if (t - 1) * b % m == w)
                L = [(g, sum(1 for u in range(m) if u % p and gcd(u, w) == g),
                      sum(1 for u in range(m) if u % p == 0 and gcd(u, w) == g))
                     for g in divisors(w)]
                Vs = [u for u in range(m) if 4 * u % m == 0 and w * u % m == 0]
                c = (m, k, lam, n, p, w, t, kappa, b0, R, L, Vs)
                if check(c):
                    return c
                break
    return None


def check(c):
    """Python mirror of `ChannelRow`."""
    m, k, lam, n, p, w, t, kappa, b0, R, L, Vs = c
    lc = {g: (a, b) for g, a, b in L}
    D = divisors(w)
    if not (m == p * w and is_prime(p) and gcd(p, w) == 1 and k - lam == n and (p - 1) % 2 == 0
            and gcd(p - 1, 2 * w) == 2 and len(D) < p and n % p == 0 and n // p % 4 == 3
            and gcd(t, m) == 1 and pow(t, p - 1, m) == 1
            and sum(pow(t, l, m) for l in range(p - 1)) % m == (p - 1) * (1 - kappa) % m
            and p * kappa % m == 0 and w * (1 - kappa) % m == 0 and p * (t - 1) % m == 0
            and (t - 1) * b0 % m == w % m):
        return False
    for r in range(n + 1):
        if is_prime(r) and n % r == 0:
            if not any(x[0] == r and all((m // g) % r ** x[1] == 0 and
                                         t % m % (m // g) % (m // g // r ** x[1]) ==
                                         r ** x[2] % (m // g // r ** x[1]) for g in D) for x in R):
                return False
    pw = [pow(t, i, m) for i in range(p - 1)]
    if not all(any(w * x % m == w * q % m for q in pw) for x in range(m) if w * x % m):
        return False
    if not all(any(z == q * w % m for q in pw) for z in range(1, m) if p * z % m == 0):
        return False
    if sum(1 for z in range(m) if p * z % m == 0) != p or sum(1 for z in range(m)
                                                               if w * z % m == 0) != w:
        return False
    for g in D:
        if lc.get(g) != (sum(1 for u in range(m) if u % p and gcd(u, w) == g),
                         sum(1 for u in range(m) if u % p == 0 and gcd(u, w) == g)):
            return False
    if not all(u < m and 4 * u % m == 0 and w * u % m == 0 for u in Vs):
        return False
    forced = {gcd(u, w) for u in Vs}
    for r in range(1, len(D) + 1):
        for N in combinations(D, r):
            if not forced & set(N):
                tot = sum(-lc[g][1] if g in N else lc[g][1] for g in D)
                if n * tot % w == 0:
                    return False
    for r in range(len(D) + 1):
        for S in combinations(D, r):
            if 1 in S and set(S) != set(D):
                tot = sum(lc[g][0] if g in S else -lc[g][1] for g in D)
                if n * tot % w == 0:
                    return False
    return 4 * w < n


def lean_list(xs, head="", width=100):
    """`head[(a, b), ...]`, wrapped after `head` with a 6-space indent when over `width`."""
    items = [("(" + ", ".join(str(y) for y in x) + ")") if isinstance(x, tuple) else str(x)
             for x in xs]
    one = "    " + head + "[" + ", ".join(items) + "]"
    if len(one) + 1 <= width:
        return one[4:]
    lines, cur = [], "    " + head + "["
    for i, it in enumerate(items):
        piece = it + (", " if i + 1 < len(items) else "]")
        if len(cur) + len(piece.rstrip()) + 1 > width:
            lines.append(cur.rstrip())
            cur = "      "
        cur += piece
    lines.append(cur)
    return "\n".join(lines)[4:]


def theorem(nid, c):
    m, k, lam, n, p, w, t, kappa, b0, R, L, Vs = c
    lam_s = f"({lam})" if lam < 0 else str(lam)
    return (f"/-- {nid}: n = {n}, m = {m} = {p} · {w}, inertia element t = {t}; "
            f"n > 4 · {w}. -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS (ZMod {m}) {k} {lam_s} :=\n"
            f"  not_hasSDS_of_channelRow (n := {n}) (p := {p}) (w := {w}) (t := {t}) (κ := {kappa})\n"
            f"    (b0 := {b0}) (R := {lean_list(R)}) (Vs := {lean_list(Vs)})\n"
            f"    {lean_list(L, '(L := ')})\n"
            f"    (by decide +kernel)\n")


def table():
    with open(ROOT / "instances.csv", encoding="utf-8") as f:
        return {r["id"]: r for r in csv.DictReader(f)}


def main():
    cmd = sys.argv[1]
    rows = table()
    if cmd == "scan":
        for nid, r in rows.items():
            if r["status"] == OPEN:
                c = certificate(r["key"])
                if c:
                    print(nid, c[0], c[3], c[4], c[5], c[6])
        return
    if cmd == "write":
        ids, folder, part = sys.argv[2].split(","), sys.argv[3], int(sys.argv[4])
        out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
        if out.exists():
            sys.exit(f"{out} exists")
        body = []
        for nid in ids:
            c = certificate(rows[nid]["key"])
            if c is None:
                sys.exit(f"{nid}: no certificate")
            body.append(theorem(nid, c))
            print(f"{nid}\tnone\tinteger channels B2/B3, n > 4 w = {4 * c[5]} "
                  f"(IntegerChannel, {folder}/Part{part:02d})"
                  f"\tSignedDifferenceSets.IntegerChannelRows.{nid.lower()}_not_hasSDS")
        out.parent.mkdir(parents=True, exist_ok=True)
        text = ("module\n\npublic import SignedDifferenceSets.IntegerChannel\n\n"
                f"/-!\n# Integer channels, rows (part {part})\n\n"
                f"Rows {', '.join(ids)}: `not_hasSDS_of_channelRow` (B2/B3 of R78) with certificates "
                "from\n`solver/channelrows.py`.\n-/\n\n@[expose] public section\n\n"
                "namespace SignedDifferenceSets\n\nnamespace IntegerChannelRows\n\n"
                "open IntegerChannel\n\n" + "\n".join(body) +
                "\nend IntegerChannelRows\n\nend SignedDifferenceSets\n")
        out.write_text(text, encoding="utf-8")
        return
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
