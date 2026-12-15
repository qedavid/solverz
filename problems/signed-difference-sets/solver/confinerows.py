"""Lean row theorems for confinement (A3 of R78, `Confinement.lean`): open rows on a cyclic group
ZMod m, m = p^2 w, p an odd prime with gcd(p, 2w) = gcd(n, w) = 1, n = k - lambda, where an inertia
element t (t = 1 mod w, t = 1 + p mod p^2, t a power of every prime r | n, r != p, mod m) confines
the SDS and the count gives n <= (p + 1) w; the row has n > (p + 1) w. The certificate is
(n, p, w, t, kappa, b0, R, L); `not_hasSDS_of_confineRow` closes the row by `decide +kernel`.

`confinerows.py write <ids> <folder> <part>`: rows `ids` (comma-separated) into
lean/SignedDifferenceSets/<folder>/Part<NN>.lean (never overwrites), and their settle lines on stdout.
`confinerows.py scan`: every open row the rule decides (id, m, n, p, w, t).
`confinerows.py write2 | scan2`: the same for p = 2 (`ConfinementTwo.lean`, F = 4, t = 5 mod 2^a).
Standard library only; Lean rechecks everything.
"""
import csv
import re
import sys
from itertools import combinations, product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OPEN = "open"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def certificate(key):
    """(m, k, lam, n, p, w, t, kappa, b0, R, L) for a cyclic row the rule decides, else None."""
    mt = KEY.fullmatch(key)
    v, k, lam, ms = int(mt[1]), int(mt[2]), int(mt[3]), [int(x) for x in mt[4].split(",")]
    n = k - lam
    if len(ms) != 1 or n <= 0:
        return None
    m = ms[0]
    for p in range(3, m):
        if not is_prime(p) or m % (p * p) or m % (p ** 3) == 0:
            continue
        w = m // (p * p)
        if gcd(p, 2 * w) != 1 or gcd(n, w) != 1:
            continue
        t = next(x for x in range(m) if x % w == 1 % w and x % (p * p) == 1 + p)
        R = []
        for r in (r for r in range(2, n + 1) if n % r == 0 and is_prime(r)):
            if r == p:
                R.append((p, 2, 0))
                continue
            e = next((e for e in range(m) if pow(r, e, m) == t), None)
            if m % r == 0 or e is None:
                break
            R.append((r, 0, e))
        else:
            kappa = next(x for x in range(m) if x % (p * p) == 1 and x % w == 0)
            b0 = next(b for b in range(m) if (t - 1) * b % m == m // p)
            L = [(g, sum(1 for u in range(m) if u % p and gcd(u, w) == g),
                  sum(1 for u in range(m) if u % p == 0 and gcd(u, w) == g)) for g in divisors(w)]
            c = (m, k, lam, n, p, w, t, kappa, b0, R, L)
            if check(c):
                return c
    return None


def check(c):
    """Python mirror of `ConfineRow`."""
    m, k, lam, n, p, w, t, kappa, b0, R, L = c
    q, mp = p * p, m // p
    lc = {g: (a, b) for g, a, b in L}
    D = divisors(w)
    if not (m == q * w and is_prime(p) and gcd(p, 2 * w) == 1 and gcd(n, w) == 1 and k - lam == n
            and gcd(t, m) == 1 and pow(t, p, m) == 1 and sum(pow(t, l, m) for l in range(p)) % m == p % m
            and (t - 1) ** 2 % m == 0 and p * (t - 1) % m == 0 and (t - 1) * mp % m == 0
            and (t - 1) * b0 % m == mp % m and q * kappa % m == 0 and w * (1 - kappa) % m == 0):
        return False
    if not all(any(s * g * kappa % m == kappa % m for s in range(m)) for g in D):
        return False
    for r in range(n + 1):
        if is_prime(r) and n % r == 0:
            if not any(x[0] == r and all((m // g) % r ** x[1] == 0 and
                                         t % m % (m // g) % (m // g // r ** x[1]) ==
                                         r ** x[2] % (m // g // r ** x[1]) for g in D) for x in R):
                return False
    for x in range(m):
        if x % p:
            gens = {i * (t - 1) * x % m for i in range(p)}
            if not all(kk * mp % m in gens for kk in range(p)):
                return False
    if sum(1 for z in range(m) if p * z % m == 0) != p or sum(1 for x in range(m) if x % p == 0) != mp:
        return False
    for g in D:
        if lc.get(g) != (sum(1 for u in range(m) if u % p and gcd(u, w) == g),
                         sum(1 for u in range(m) if u % p == 0 and gcd(u, w) == g)):
            return False
    for r in range(len(D) + 1):
        for S in combinations(D, r):
            if 1 in S and set(S) != set(D):
                tot = sum(lc[g][0] if g in S else -lc[g][1] for g in D)
                if n * tot % (p * w) == 0:
                    return False
    return mp * (p * p - 1) < p * (p - 1) * n


def lean_list(xs, head="", width=100):
    """`head[(a, b), ...]`, wrapped after `head` with a 6-space indent when over `width`."""
    items = ["(" + ", ".join(str(y) for y in x) + ")" for x in xs]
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
    m, k, lam, n, p, w, t, kappa, b0, R, L = c
    lam_s = f"({lam})" if lam < 0 else str(lam)
    return (f"/-- {nid}: n = {n}, m = {m} = {p}² · {w}, inertia element t = {t}; "
            f"n > ({p} + 1) · {w}. -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS (ZMod {m}) {k} {lam_s} :=\n"
            f"  not_hasSDS_of_confineRow (n := {n}) (p := {p}) (w := {w}) (t := {t}) (κ := {kappa})\n"
            f"    (b0 := {b0}) (R := {lean_list(R)})\n"
            f"    {lean_list(L, '(L := ')})\n"
            f"    (by decide +kernel)\n")


def table():
    with open(ROOT / "instances.csv", encoding="utf-8") as f:
        return {r["id"]: r for r in csv.DictReader(f)}


TWO_F = 4  # p = 2: confine with F = 4 (t = 5 mod 2^a), so A = {x : 2^a/4 | x}


def certificate_two(key):
    """(m, k, lam, n, a, w, t, r, c, C, kappa, b0, NA, R, L) for a p = 2 row (ConfinementTwo)."""
    mt = KEY.fullmatch(key)
    k, lam, ms = int(mt[2]), int(mt[3]), [int(x) for x in mt[4].split(",")]
    n = k - lam
    if len(ms) != 1 or n <= 0:
        return None
    m = ms[0]
    a = (m & -m).bit_length() - 1
    q, w = 2 ** a, m >> a
    if a < 3 or w < 2 or gcd(n, w) != 1 or 4 * (m // (q // TWO_F)) >= 2 * n:
        return None
    t = next(x for x in range(m) if x % w == 1 and x % q == 5)
    r = next(r for r in range(1, m + 1) if pow(t, r, m) == 1)
    c, C = q // TWO_F, q // TWO_F
    S = sum(pow(t, l, m) for l in range(r)) % m
    kappa = next(x for x in range(m) if x % q == 1 and x % w == 0)
    b0 = next((b for b in range(m) if (t - 1) * b % m == m // c), None)
    R = []
    for p in (p for p in range(2, n + 1) if n % p == 0 and is_prime(p)):
        if p == 2:
            R.append((2, a, 0))
            continue
        e = next((e for e in range(m) if pow(p, e, m) == t), None)
        if e is None:
            return None
        R.append((p, 0, e))
    NA = sum(1 for x in range(m) if x % C == 0)
    L = [(g, sum(1 for u in range(m) if u % 2 and gcd(u, w) == g)) for g in divisors(w)]
    cc = (m, k, lam, n, a, w, t, r, c, C, kappa, b0, NA, R, L)
    return cc if b0 is not None and S and check_two(cc) else None


def check_two(cc):
    """Python mirror of `ConfineTwoRow`."""
    m, k, lam, n, a, w, t, r, c, C, kappa, b0, NA, R, L = cc
    half = m // 2
    S = sum(pow(t, l, m) for l in range(r)) % m
    D = divisors(w)
    lc = dict(L)
    if not (m == 2 ** a * w and a > 0 and w % 2 and gcd(n, w) == 1 and gcd(c, w) == 1 and 2 * w < m
            and k - lam == n and gcd(t, m) == 1 and pow(t, r, m) == 1 and r % 2 == 0
            and any(s * S * kappa % m == c * kappa % m for s in range(m))
            and any(s * S * (1 - kappa) % m == (1 - kappa) % m for s in range(m))
            and c * half % m == 0 and m % c == 0 and c > 0 and half % C == 0):
        return False
    if not all(any(s * g * kappa % m == kappa % m for s in range(m)) for g in D):
        return False
    for p in range(n + 1):
        if is_prime(p) and n % p == 0:
            if not any(x[0] == p and all((m // g) % p ** x[1] == 0 and
                                         t % m % (m // g) % (m // g // p ** x[1]) ==
                                         p ** x[2] % (m // g // p ** x[1]) for g in D) for x in R):
                return False
    if not ((t - 1) * b0 % m == m // c % m and t * half % m == half):
        return False
    if not all(any(pow(t, i, m) * x % m == (x + half) % m for i in range(r))
               for x in range(m) if x % C):
        return False
    if sum(1 for z in range(m) if 2 * z % m == 0) != 2 or sum(1 for x in range(m) if x % C == 0) != NA:
        return False
    if any(lc.get(g) != sum(1 for u in range(m) if u % 2 and gcd(u, w) == g) for g in D):
        return False
    for assign in product(range(3), repeat=len(D)):
        S0 = {g for g, s in zip(D, assign) if s == 0}
        S1 = {g for g, s in zip(D, assign) if s == 1}
        if 1 in S0 and S0 != set(D):
            tot = sum(lc[g] if g in S0 else (-lc[g] if g in S1 else 0) for g in D)
            if n * tot % half == 0:
                return False
    return 4 * NA < 2 * n


def theorem_two(nid, cc):
    m, k, lam, n, a, w, t, r, c, C, kappa, b0, NA, R, L = cc
    lam_s = f"({lam})" if lam < 0 else str(lam)
    return (f"/-- {nid}: n = {n}, m = {m} = 2^{a} · {w}, t = {t} (order {r}); "
            f"2 n > 4 · {NA}. -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS (ZMod {m}) {k} {lam_s} :=\n"
            f"  not_hasSDS_of_confineTwoRow (n := {n}) (a := {a}) (w := {w}) (t := {t}) (r := {r})\n"
            f"    (c := {c}) (C := {C}) (κ := {kappa}) (b0 := {b0}) (NA := {NA})\n"
            f"    (R := {lean_list(R)}) (L := {lean_list(L)})\n"
            f"    (by decide +kernel)\n")


def main():
    rows = table()
    if sys.argv[1] in ("scan", "scan2"):
        cert = certificate if sys.argv[1] == "scan" else certificate_two
        for nid, r in rows.items():
            if r["status"] == OPEN and (c := cert(r["key"])):
                print(nid, *c[:7], sep="\t")
        return
    if sys.argv[1] == "write2":
        return write_two(rows, sys.argv[2].split(","), sys.argv[3], int(sys.argv[4]))
    ids, folder, part = sys.argv[2].split(","), sys.argv[3], int(sys.argv[4])
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
    if out.exists():
        raise SystemExit(f"{out} exists")
    body = []
    for nid in ids:
        r = rows[nid]
        c = certificate(r["key"])
        assert r["status"] == OPEN and c and check(c), nid
        body.append(theorem(nid, c))
        print(f"{nid}\tnone\tconfinement A3, n > (p + 1) w (Confinement, {folder}/Part{part:02d})\t"
              f"SignedDifferenceSets.{folder}.{nid.lower()}_not_hasSDS")
    head = (f"module\n\npublic import SignedDifferenceSets.Confinement\n\n/-!\n"
            f"# Rows killed by confinement (A3 of R78), part {part:02d}\n\n"
            f"{len(ids)} open rows ({ids[0]} to {ids[-1]}) on ZMod (p² w): an inertia element of order "
            f"p confines\nthe SDS and the count gives n ≤ (p + 1) w; `not_hasSDS_of_confineRow` "
            f"(generated by\n`solver/confinerows.py`).\n-/\n\n"
            f"@[expose] public section\n\nnamespace SignedDifferenceSets.{folder}\n\n"
            f"open Confinement\n\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(head + "\n".join(body) + f"\nend SignedDifferenceSets.{folder}\n",
                   encoding="utf-8", newline="\n")


def write_two(rows, ids, folder, part):
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
    if out.exists():
        raise SystemExit(f"{out} exists")
    body = []
    for nid in ids:
        r = rows[nid]
        c = certificate_two(r["key"])
        assert r["status"] == OPEN and c, nid
        body.append(theorem_two(nid, c))
        print(f"{nid}\tnone\tconfinement A3 at p = 2, F = 4 (ConfinementTwo, {folder}/Part{part:02d})\t"
              f"SignedDifferenceSets.{folder}.{nid.lower()}_not_hasSDS")
    head = (f"module\n\npublic import SignedDifferenceSets.ConfinementTwo\n\n/-!\n"
            f"# Rows killed by confinement (A3 of R78) at p = 2, part {part:02d}\n\n"
            f"{len(ids)} open rows ({ids[0]} to {ids[-1]}) on ZMod (2^a w): t ≡ 5 (mod 2^a) confines "
            f"the SDS\n(F = 4) and the count gives 2 n ≤ 4 #{{C ∣ x}}; `not_hasSDS_of_confineTwoRow` "
            f"(generated by\n`solver/confinerows.py write2`).\n-/\n\n"
            f"@[expose] public section\n\nnamespace SignedDifferenceSets.{folder}\n\n"
            f"open Confinement\n\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(head + "\n".join(body) + f"\nend SignedDifferenceSets.{folder}\n",
                   encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
