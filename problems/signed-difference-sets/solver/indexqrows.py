"""Lean row theorems for F4's index-q reduction, counting form (H133, `IndexQ.lean`).

C9's multipliers T (t prime to v, t = q^f mod every factor for each prime q | n, t != 1) fix a
translate of an SDS, so sum_x (D x - D(x + p))^2 = 2n has its terms zero where t x = x + p for
some t in T and at most 4 elsewhere: no SDS when 4 * #{x : t x != x + p for all t} < 2n. The
certificate is T and the shift p (its number in `Indexed`'s mixed radix, first factor most
significant); `not_hasSDS_of_forcedRow` closes the row by `decide +kernel`.

`indexqrows.py count <ids>`: each row's multipliers and best shift (id, n, |T|, p, count, 2n).
`indexqrows.py write <ids> <folder> <part>`: rows `ids` (comma-separated) into
lean/SignedDifferenceSets/<folder>/Part<NN>.lean (never overwrites), settle lines on stdout.
`indexqrows.py scan`: every open row the rule decides.
Standard library only; Lean rechecks everything.
"""
import csv
import itertools
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OPEN = "open"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def parse(key):
    m = KEY.fullmatch(key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]


def multipliers(ms, n):
    """C9's t < lcm(ms), t != 1: prime to v and = q^f mod every factor for each prime q | n."""
    v = math.prod(ms)
    e = math.lcm(*ms)
    qs = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
    pows = [{pow(q, f, e) for f in range(v)} for q in qs]
    return [t for t in range(2, e) if math.gcd(t, v) == 1 and all(t in P for P in pows)]


def number(ms, x):
    i = 0
    for m, a in zip(ms, x):
        i = i * m + a
    return i


def best_shift(ms, ts):
    """(count, p) with the fewest x : t x != x + p for all t, over every p != 0. x is forced for p
    exactly when p = (t - 1) x for some t, so count(p) = v - #{x : p in {(t - 1) x : t}}."""
    elems = list(itertools.product(*[range(m) for m in ms]))
    hits = {}
    for x in elems:
        for p in {tuple((t - 1) * a % m for a, m in zip(x, ms)) for t in ts}:
            hits[p] = hits.get(p, 0) + 1
    v = len(elems)
    zero = tuple(0 for _ in ms)
    best = None
    for p in elems[1:]:
        c = v - hits.get(p, 0)
        if best is None or c < best[0] or (c == best[0] and number(ms, p) < best[1]):
            best = (c, number(ms, p))
    return best


def certificate(key):
    """(ms, k, lam, ts, p, count, n) when the rule decides the row, else None."""
    v, k, lam, ms = parse(key)
    n = k - lam
    if n <= 0 or math.gcd(v, n) != 1:
        return None
    ts = multipliers(ms, n)
    if not ts:
        return None
    count, p = best_shift(ms, ts)
    if 4 * count >= 2 * n:
        return None
    return ms, k, lam, ts, p, count, n


def group(ms):
    return " × ".join(f"ZMod {x}" for x in ms)


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


WIDTH = 100


def wrap(items, first, indent):
    """`items` joined by ', ' after `first`, broken into lines of at most WIDTH characters."""
    lines, cur = [], first
    for i, it in enumerate(items):
        piece = it + (", " if i + 1 < len(items) else "")
        if len(cur) + len(piece.rstrip()) > WIDTH - 2:
            lines.append(cur.rstrip())
            cur = " " * indent
        cur += piece
    lines.append(cur)
    return "\n".join(lines)


def theorem(nid, c):
    ms, k, lam, ts, p, count, n = c
    lam_s = f"({lam})" if lam < 0 else str(lam)
    tsline = f"    (ts := {lean_list(ts)}) (p := {p}) (by decide +kernel) _\n"
    if len(tsline) - 1 > WIDTH:
        tsline = (wrap([str(t) for t in ts], "    (ts := [", 6) + "])\n"
                  f"    (p := {p}) (by decide +kernel) _\n")
    return (f"/-- {nid}: n = {n}, {len(ts)} multipliers, shift number {p}: "
            f"4 · {count} < {2 * n}. -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS ({group(ms)}) {k} {lam_s} :=\n"
            f"  not_hasSDS_of_forcedRow (ms := {lean_list(ms)})\n" + tsline)


def table():
    with open(ROOT / "instances.csv", encoding="utf-8") as f:
        return {r["id"]: r for r in csv.DictReader(f)}


def main():
    rows = table()
    if sys.argv[1] == "scan":
        for nid, r in rows.items():
            if r["status"] == OPEN and (c := certificate(r["key"])):
                print(nid, r["key"], c[5], 2 * c[6], sep="\t", flush=True)
        return
    if sys.argv[1] == "count":
        for nid in sys.argv[2].split(","):
            v, k, lam, ms = parse(rows[nid]["key"])
            ts = multipliers(ms, k - lam)
            print(nid, k - lam, ts, *(best_shift(ms, ts) if ts else ()), 2 * (k - lam), sep="\t")
        return
    ids, folder, part = sys.argv[2].split(","), sys.argv[3], int(sys.argv[4])
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
    if out.exists():
        raise SystemExit(f"{out} exists")
    body = []
    for nid in ids:
        r = rows[nid]
        c = certificate(r["key"])
        assert r["status"] == OPEN and c, nid
        body.append(theorem(nid, c))
        print(f"{nid}\tnone\tindex-q forced zeros (IndexQ, {folder}/Part{part:02d})\t"
              f"SignedDifferenceSets.{folder}.{nid.lower()}_not_hasSDS")
    idline = f"{len(ids)} open rows ({', '.join(ids)}): C9's multipliers force\n"
    if len(idline) - 1 > WIDTH:
        idline = wrap(ids, f"{len(ids)} open rows (", 0) + "):\nC9's multipliers force\n"
    head = (f"module\n\npublic import SignedDifferenceSets.IndexQ\n\n/-!\n"
            f"# Rows killed by F4's index-q reduction, counting form (H133), part {part:02d}\n\n"
            + idline +
            f"`D x = D (x + p)` at all but `count` elements and `4 · count < 2 n`; "
            f"`not_hasSDS_of_forcedRow`\n(generated by `solver/indexqrows.py`).\n-/\n\n"
            f"@[expose] public section\n\nnamespace SignedDifferenceSets.{folder}\n\n"
            f"open IndexQ\n\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(head + "\n".join(body) + f"\nend SignedDifferenceSets.{folder}\n",
                   encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
