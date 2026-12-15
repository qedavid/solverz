"""Lean row theorems for Rule Q's plain bound L0 (round 4, review R88; `RuleQ.lean`).

C9's multipliers M fix a translate of an SDS. For `g` of odd order `m`, `x` is forced when every
`x + i g` (i < m) is `u x` for some `u` in the certificate's `us` (a subset of M containing 1);
no SDS when `U (m^2 - 1) < m (m - 1) n`, U = #{x not forced}. The certificate is `us`, the number
of `g` (`Indexed`'s mixed radix, first factor most significant) and `m`.

`ruleqrows.py count <ids>`: each row's best certificate (id, m, g, |us|, U (m^2-1), m (m-1) n).
`ruleqrows.py write <ids> <folder> <part>`: rows into lean/SignedDifferenceSets/<folder>/Part<NN>.lean
(never overwrites), settle lines on stdout. Standard library only; Lean rechecks everything.
"""
import itertools
import math
import sys

from indexqrows import OPEN, ROOT, WIDTH, group, is_prime, lean_list, number, parse, table, wrap


def c9_group(ms, n):
    """C9's t < lcm(ms), 1 included: prime to v and = q^f mod e for each prime q | n."""
    v, e = math.prod(ms), math.lcm(*ms)
    qs = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
    pows = [{pow(q, f, e) for f in range(v)} for q in qs]
    return [t for t in range(1, e) if math.gcd(t, v) == 1 and all(t in P for P in pows)]


# Rows whose multipliers come from C73 (R-fix): id -> p (p || n, p || v).
RAM = {"N33706": 13, "N28031": 17, "N28089": 17, "N34647": 5, "N51340": 3, "N51433": 3}


def ram_group(ms, n, p):
    """C73's u < lcm(ms): prime to v, u = 1 mod p, u = p^f mod gcd(v/p, e), u = q^f mod e for the
    other primes q | n (q prime to v)."""
    v, e = math.prod(ms), math.lcm(*ms)
    gV = math.gcd(v // p, e)
    pw = {pow(p, f, gV) for f in range(v)}
    qs = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q) and q != p]
    assert all(v % q for q in qs)
    pows = [{pow(q, f, e) for f in range(v)} for q in qs]
    return [u for u in range(1, e) if math.gcd(u, v) == 1 and u % p == 1 and u % gV in pw
            and all(u in P for P in pows)]


def ram_s(key):
    v, k, lam, ms = parse(key)
    s = math.isqrt(k + lam * (v - 1))
    assert s * s == k + lam * (v - 1)
    return s


def certificate(key, nid=None):
    """(ms, k, lam, us, g, m, U, n) with the smallest U (m^2 - 1) - m (m - 1) n < 0, else None."""
    v, k, lam, ms = parse(key)
    n = k - lam
    if nid in RAM:
        M = ram_group(ms, n, RAM[nid])
    elif n <= 0 or math.gcd(v, n) != 1:
        return None
    else:
        M = c9_group(ms, n)
    elems = list(itertools.product(*[range(d) for d in ms]))
    best = None
    seen = set()
    for x in elems[1:]:
        order = math.lcm(*[d // math.gcd(a, d) for a, d in zip(x, ms)])
        if order % 2 == 0 or not is_prime(order):
            continue
        m = order
        P = {tuple(i * a % d for a, d in zip(x, ms)) for i in range(m)}
        key_p = frozenset(P)
        if key_p in seen:
            continue
        seen.add(key_p)
        # the multipliers that move some y within its coset
        us = [u for u in M if u == 1 or any(
            tuple(u * a % d for a, d in zip(y, ms)) in
            {tuple((a + b) % d for a, b, d in zip(y, p, ms)) for p in P} for y in elems)]
        cnt = 0
        for y in elems:
            img = {tuple(u * a % d for a, d in zip(y, ms)) for u in us}
            if not all(tuple((a + b) % d for a, b, d in zip(y, p, ms)) in img for p in P):
                cnt += 1
        if cnt * (m * m - 1) < m * (m - 1) * n:
            c = (ms, k, lam, us, number(ms, x), m, cnt, n)
            if best is None or (len(us), cnt) < (len(best[3]), best[6]):
                best = c
    return best


def theorem(nid, c):
    ms, k, lam, us, g, m, cnt, n = c
    lam_s = f"({lam})" if lam < 0 else str(lam)
    if nid in RAM:
        p = RAM[nid]
        return (f"/-- {nid}: n = {n}, C73's multipliers (p = {p}), |P| = {m} (generator {g}):\n"
                f"{cnt} unforced, {cnt} · {m * m - 1} < {m * (m - 1) * n}. -/\n"
                f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS ({group(ms)}) {k} {lam_s} :=\n"
                f"  not_hasSDS_of_qRamRow (ms := {lean_list(ms)}) (p := {p}) "
                f"(m' := {math.prod(ms) // p}) (s := {ram_s(rows_key(c))})\n"
                + wrap([str(t) for t in us], "    (us := [", 6) + "])\n"
                f"    (g := {g}) (m := {m}) (by decide +kernel) _\n")
    usline = f"    (us := {lean_list(us)}) (g := {g}) (m := {m}) (by decide +kernel) _\n"
    if len(usline) - 1 > WIDTH:
        usline = (wrap([str(t) for t in us], "    (us := [", 6) + "])\n"
                  f"    (g := {g}) (m := {m}) (by decide +kernel) _\n")
    return (f"/-- {nid}: n = {n}, |P| = {m} (generator number {g}), {len(us)} multipliers: "
            f"{cnt} unforced,\n{cnt} · {m * m - 1} < {m * (m - 1) * n}. -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS ({group(ms)}) {k} {lam_s} :=\n"
            f"  not_hasSDS_of_qRow (ms := {lean_list(ms)})\n" + usline)


def rows_key(c):
    ms, k, lam = c[0], c[1], c[2]
    return f"SDS({math.prod(ms)},{k},{lam},[{','.join(map(str, ms))}])"


def main():
    rows = table()
    if sys.argv[1] == "count":
        for nid in sys.argv[2].split(","):
            c = certificate(rows[nid]["key"], nid)
            if c is None:
                print(nid, "none", sep="\t", flush=True)
                continue
            ms, k, lam, us, g, m, cnt, n = c
            print(nid, m, g, len(us), cnt * (m * m - 1), m * (m - 1) * n, sep="\t", flush=True)
        return
    ids, folder, part = sys.argv[2].split(","), sys.argv[3], int(sys.argv[4])
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
    if out.exists():
        raise SystemExit(f"{out} exists")
    body = []
    for nid in ids:
        r = rows[nid]
        c = certificate(r["key"], nid)
        assert r["status"] == OPEN and c, nid
        body.append(theorem(nid, c))
        print(f"{nid}\tnone\tRule Q plain bound L0, R88 (RuleQ, {folder}/Part{part:02d})\t"
              f"SignedDifferenceSets.{folder}.{nid.lower()}_not_hasSDS")
    idline = wrap(ids, f"{len(ids)} open rows (", 0) + "):\nC9's multipliers make the cosets\n"
    imp = "RuleQRam" if any(i in RAM for i in ids) else "RuleQ"
    head = (f"module\n\npublic import SignedDifferenceSets.{imp}\n\n/-!\n"
            f"# Rows killed by Rule Q's plain bound L0 (R88), part {part:02d}\n\n"
            + idline +
            f"of `P = ⟨g⟩` constant off `count` elements and `count (m² − 1) < m (m − 1) n`;\n"
            f"`not_hasSDS_of_qRow` (generated by `solver/ruleqrows.py`).\n-/\n\n"
            f"@[expose] public section\n\nnamespace SignedDifferenceSets.{folder}\n\n"
            f"open RuleQ\n\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    text = head + "\n".join(body) + f"\nend SignedDifferenceSets.{folder}\n"
    bad = [ln for ln in text.splitlines() if len(ln) > WIDTH]
    assert not bad, bad
    out.write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
