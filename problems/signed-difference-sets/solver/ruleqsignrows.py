"""Lean row theorems for Rule Q with signs, L1/L2 (round 4, review R88; `RuleQSign.lean`).

C9's multipliers M fix a translate of an SDS; take it with sign sum s >= 0 (else -D). For P = <g> of
order m the cosets' plus/minus counts (a, b) sum to A = (k+s)/2, B = (k-s)/2 and sum (a-b)^2 to
T = n + m lam. The certificate: the cosets grouped into M-orbits, each with a representative c0 whose
classes (M-orbit cap coset, head first) bound its (a, b), and members c = u c0 (j = 0, w = u mod m);
the bit DP over the groups (widths Wb = 2(B+1), Wt = 2(T+1)) must miss (A, B, T).

`ruleqsignrows.py count <ids> [tsv]`: per row the DP's size and verdict (P from R88's dp-sign96.tsv).
`ruleqsignrows.py write <ids> <folder> <part> [tsv]`: rows into lean/SignedDifferenceSets/<folder>/
Part<NN>.lean (never overwrites), settle lines on stdout. Standard library only; Lean rechecks.
"""
import ast
import itertools
import math
import sys
import time

from indexqrows import OPEN, ROOT, WIDTH, group, lean_list, number, parse, table, wrap
from ruleqrows import RAM, c9_group, ram_group

R88 = ROOT / "scratch" / "refuter" / "r4q" / "dp-sign96.tsv"


def p_of(tsv):
    """id -> (m, generator coordinates) from R88's dp-sign96.tsv."""
    out = {}
    for ln in open(tsv, encoding="utf-8"):
        f = ln.rstrip("\n").split("\t")
        if len(f) >= 6:
            t = ast.literal_eval(f[5])
            out[f[0]] = (t[0], t[1])
    return out


def allowed(sizes):
    r = [(0, 0)]
    for s in reversed(sizes):
        new = r + [(a + s, b) for a, b in r] + [(a, b + s) for a, b in r]
        r = list(dict.fromkeys(new))
    return r


def sqd(a, b):
    return (a - b) ** 2


def enc(Wb, Wt, a, b, t):
    return (a * Wb + b) * Wt + t


def box(A, B, T, Wb, Wt):
    row = 0
    for b in range(B + 1):
        row |= (2 ** (T + 1) - 1) << (b * Wt)
    out = 0
    for a in range(A + 1):
        out |= row << (a * Wb * Wt)
    return out


def dp(groups, A, B, T):
    Wb, Wt = 2 * (B + 1), 2 * (T + 1)
    bx = box(A, B, T, Wb, Wt)
    S = 1
    for mu, opts in groups:
        acc = 0
        for a, b in opts:
            if mu * a <= A and mu * b <= B and mu * sqd(a, b) <= T:
                acc |= S << enc(Wb, Wt, mu * a, mu * b, mu * sqd(a, b))
        S = acc & bx
    return (S >> enc(Wb, Wt, A, B, T)) & 1, Wb, Wt


def certificate(key, m, gc, nid=None):
    """(ms, k, lam, us, g, m, os, s, A, B, T, Wb, Wt, hit, bits) for P = <gc>."""
    v, k, lam, ms = parse(key)
    n = k - lam
    M = ram_group(ms, n, RAM[nid]) if nid in RAM else c9_group(ms, n)
    s = math.isqrt(k + lam * (v - 1))
    assert s * s == k + lam * (v - 1)
    A, B, T = (k + s) // 2, (k - s) // 2, n + m * lam
    elems = list(itertools.product(*[range(d) for d in ms]))
    idx = {x: number(ms, x) for x in elems}

    def add(x, y):
        return tuple((a + b) % d for a, b, d in zip(x, y, ms))

    def mul(u, x):
        return tuple(u * a % d for a, d in zip(x, ms))

    gpos = [tuple(i * a % d for a, d in zip(gc, ms)) for i in range(m)]
    assert len(set(gpos)) == m and mul(m, gc) == tuple(0 for _ in ms)
    coset = {}
    for x in elems:
        if x not in coset:
            for p in gpos:
                coset[add(x, p)] = x
    used = {1}
    os_, done = [], set()
    for c0 in sorted(set(coset.values()), key=lambda x: idx[x]):
        if c0 in done:
            continue
        # classes of c0's coset: positions j, head = least position of its M-orbit
        pos = {add(c0, gpos[j]): j for j in range(m)}
        cls, seen = [], set()
        for r in range(m):
            if r in seen:
                continue
            cl = [r]
            seen.add(r)
            for j in range(m):
                if j in seen:
                    continue
                u = next((u for u in M if pos.get(mul(u, add(c0, gpos[r]))) == j), None)
                if u is not None:
                    cl.append(j)
                    seen.add(j)
                    used.add(u)
            cls.append(cl)
        members, hit = [], set()
        for u in M:
            c = mul(u, c0)
            if coset[c] in hit:
                continue
            hit.add(coset[c])
            used.add(u)
            members.append((idx[c], u, 0, u % m))
        done |= {coset[mul(u, c0)] for u in M}
        os_.append((idx[c0], cls, members))
    groups = [(len(o[2]), allowed([len(c) for c in o[1]])) for o in os_]
    hit, Wb, Wt = dp(groups, A, B, T)
    us = sorted(used)
    return (ms, k, lam, us, number(ms, gc), m, os_, s, A, B, T, Wb, Wt, hit,
            enc(Wb, Wt, A, B, T))


def lean_os(os_):
    out = []
    for c0, cls, members in os_:
        cl = "[" + ", ".join(lean_list(c) for c in cls) + "]"
        mem = "[" + ", ".join(f"({c}, {u}, {j}, {w})" for c, u, j, w in members) + "]"
        out.append(f"({c0}, {cl}, {mem})")
    return out


def theorem(nid, c):
    ms, k, lam, us, g, m, os_, s, A, B, T, Wb, Wt, hit, bits = c
    lam_s = f"({lam})" if lam < 0 else str(lam)
    return (f"/-- {nid}: n = {k - lam}, |P| = {m}, {len(os_)} coset orbits, s = {s}: the DP misses "
            f"({A}, {B}, {T}). -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS ({group(ms)}) {k} {lam_s} :=\n"
            + (f"  not_hasSDS_of_signRow (ms := {lean_list(ms)})\n" if nid not in RAM else
               f"  not_hasSDS_of_signRamRow (ms := {lean_list(ms)}) (p := {RAM[nid]}) "
               f"(m' := {math.prod(ms) // RAM[nid]})\n")
            + wrap([str(t) for t in us], "    (us := [", 6) + "])\n"
            f"    (g := {g}) (m := {m}) (s := {s}) (A := {A}) (B := {B}) (T := {T}) "
            f"(Wb := {Wb}) (Wt := {Wt})\n"
            + wrap(", ".join(lean_os(os_)).split(", "), "    (os := [", 6) + "])\n"
            f"    (by decide +kernel) _\n")


def main():
    rows = table()
    cmd = sys.argv[1]
    ids = sys.argv[2].split(",")
    tsv = sys.argv[5] if cmd == "write" and len(sys.argv) > 5 else (
        sys.argv[3] if cmd == "count" and len(sys.argv) > 3 else R88)
    ps = p_of(tsv)
    if cmd == "count":
        for nid in ids:
            t0 = time.time()
            m, gc = ps[nid]
            c = certificate(rows[nid]["key"], m, tuple(gc), nid)
            print(nid, m, len(c[3]), len(c[6]), c[8], c[9], c[10], c[14], "hit" if c[13] else "KILL",
                  f"{time.time() - t0:.1f}s", sep="\t", flush=True)
        return
    folder, part = sys.argv[3], int(sys.argv[4])
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
    if out.exists():
        raise SystemExit(f"{out} exists")
    body = []
    for nid in ids:
        r = rows[nid]
        m, gc = ps[nid]
        c = certificate(r["key"], m, tuple(gc), nid)
        assert r["status"] == OPEN and not c[13], nid
        body.append(theorem(nid, c))
        print(f"{nid}\tnone\tRule Q with signs L1/L2, R88 (RuleQSign, {folder}/Part{part:02d})\t"
              f"SignedDifferenceSets.{folder}.{nid.lower()}_not_hasSDS")
    idline = wrap(ids, f"{len(ids)} open rows (", 0) + "):\nC9's multipliers fix the classes of\n"
    imp = "RuleQRam" if any(i in RAM for i in ids) else "RuleQSign"
    head = (f"module\n\npublic import SignedDifferenceSets.{imp}\n\n/-!\n"
            f"# Rows killed by Rule Q with signs, L1/L2 (R88), part {part:02d}\n\n"
            + idline +
            f"the cosets of `P = ⟨g⟩`; the bit DP over the coset orbits misses `(A, B, n + m λ)`;\n"
            f"`not_hasSDS_of_signRow` (generated by `solver/ruleqsignrows.py`).\n-/\n\n"
            f"@[expose] public section\n\n-- one kernel check at a time\nset_option Elab.async false\n\n"
            f"namespace SignedDifferenceSets.{folder}\n\nopen RuleQ\n\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    text = head + "\n".join(body) + f"\nend SignedDifferenceSets.{folder}\n"
    bad = [i for i, ln in enumerate(text.splitlines()) if len(ln) > WIDTH]
    assert not bad, bad
    out.write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
