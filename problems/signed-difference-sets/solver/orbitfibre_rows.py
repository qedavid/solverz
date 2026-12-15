"""Rows for the orbit-fibre rules (OrbitFibres.lean): R73's L2 rules 1 (orbit-count lift) and 2
(value sets one level up), as one check.

A row (v, k, lam, ms) with n = k - lam = q^2, gcd(v, n) = 1, s^2 = k + lam (v - 1); H = Grp ds
(ds = gcd(m_i, d)) self-conjugate for q, K = Grp es (es = gcd(m_i, d')), d | d' (rule 1: K = G).
ts = C9's group M (all of it). The certificate: the M-classes of H, each with its members, and
over its representative the K-points in groups and the G-points in blocks (Stab-orbits).
`check` mirrors OrbitFibres.rowCheck (the Lean check decides it again).
Usage: python orbitfibre_rows.py stats | gen <out dir> <part> <id> ...
"""
import csv
import math
import os
import re
import sys

WT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def parse(key):
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]


def primes_of(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def decode(ms, i):
    xs = []
    for m in reversed(ms):
        xs.append(i % m)
        i //= m
    return xs[::-1]


def encode(ms, xs):
    i = 0
    for m, x in zip(ms, xs):
        i = i * m + x
    return i


def qidx(ms, ds, i):
    return encode(ds, [x % d for x, d in zip(decode(ms, i), ds)])


def mulidx(ms, i, t):
    return encode(ms, [x * t % m for x, m in zip(decode(ms, i), ms)])


def mult_group(q, e):
    """C9's M = the t mod e in <p mod e> for every prime p | q."""
    if e == 1:
        return [0]
    gens = []
    for p in primes_of(q):
        s, x = set(), 1 % e
        while x not in s:
            s.add(x)
            x = x * p % e
        gens.append(s)
    return sorted(t for t in range(e) if math.gcd(t, e) == 1 and all(t in g for g in gens))


def cert(ms, ds, es, ts):
    """Classes [(rep, members, groups)], groups [(kpts, blocks)]."""
    v, NK, NH = math.prod(ms), math.prod(es), math.prod(ds)
    seen, classes = set(), []
    for rep in range(NH):
        if rep in seen:
            continue
        mem = sorted({mulidx(ds, rep, t) for t in ts})
        seen |= set(mem)
        stab = [t for t in ts if mulidx(ds, rep, t) == rep]
        kpts = [y for y in range(NK) if qidx(es, ds, y) == rep]
        kseen, groups = set(), []
        for y in kpts:
            if y in kseen:
                continue
            ko = sorted({mulidx(es, y, t) for t in stab})
            kseen |= set(ko)
            xs = [x for x in range(v) if qidx(ms, es, x) in ko]
            xseen, blocks = set(), []
            for x in xs:
                if x in xseen:
                    continue
                o = sorted({mulidx(ms, x, t) for t in stab})
                xseen |= set(o)
                blocks.append(o)
            groups.append((ko, blocks))
        classes.append((rep, mem, groups))
    return classes


def class_set(ms, es, groups, T, k):
    """Reachable (sum, sq, wt) over the representative's fibre (sq <= T, wt <= k)."""
    fib = {(0, 0, 0)}
    big = 0
    for kpts, blocks in groups:
        st = {(tuple(0 for _ in kpts), 0)}
        for B in blocks:
            cnt = [sum(1 for x in B if qidx(ms, es, x) == y) for y in kpts]
            st = {(tuple(a + d * c for a, c in zip(vec, cnt)), w + abs(d) * len(B))
                  for vec, w in st for d in (-1, 0, 1)}
            big = max(big, len(st))
        gt = {(sum(vec), sum(a * a for a in vec), w) for vec, w in st}
        fib = {(a + a2, b + b2, c + c2) for a, b, c in fib for a2, b2, c2 in gt
               if b + b2 <= T and c + c2 <= k}
        big = max(big, len(fib))
    return fib, big


def check(row, d, d2, stats=None):
    v, k, lam, ms = row
    q = math.isqrt(k - lam)
    s = math.isqrt(k + lam * (v - 1))
    e = math.lcm(*ms)
    ds = [math.gcd(m, d) for m in ms]
    es = [math.gcd(m, d2) for m in ms]
    NH, NK = math.prod(ds), math.prod(es)
    c2 = v // NK
    T = q * q + lam * c2
    ts = mult_group(q, e)
    classes = cert(ms, ds, es, ts)
    sets = []
    big = 0
    for rep, mem, groups in classes:
        fib, b = class_set(ms, es, groups, T, k)
        big = max(big, b)
        sets.append(fib)
    knap_big = 0
    for eps in (1, -1):
        if (s - eps * q) % NH:
            continue
        b = (s - eps * q) // NH
        for h0 in range(NH):
            if any(mulidx(ds, h0, t) != h0 for t in ts):
                continue
            S = {(0, 0)}
            for (rep, mem, groups), fib in zip(classes, sets):
                tgt = b + (eps * q if rep == h0 else 0)
                n = len(mem)
                opts = {(sq, w) for a, sq, w in fib if a == tgt}
                S = {(A + n * sq, B + n * w) for A, B in S for sq, w in opts
                     if A + n * sq <= T and B + n * w <= k}
                knap_big = max(knap_big, len(S))
            if (T, k) in S:
                return False
    if stats is not None:
        stats.update(ts=len(ts), classes=len(classes), big=big, knap=knap_big, T=T, NH=NH, NK=NK)
    return True


def rows_of_hits():
    inst = {r["id"]: r for r in csv.DictReader(open(os.path.join(WT, "instances.csv"), encoding="utf-8"))}
    out = []
    l2 = os.path.join(WT, "scratch", "ideator", "l2")
    for fn in ("f3_hits.tsv", "f4p_hits_L.tsv"):
        for line in open(os.path.join(l2, fn), encoding="utf-8"):
            f = line.rstrip("\n").split("\t")
            tag = eval(f[7])  # the ideator's tuple, e.g. ('F4', 8, 24)
            if tag[0] == "skip":
                continue
            row = parse(inst[f[0]]["key"])
            d = tag[1]
            d2 = tag[2] if tag[0] == "F4" else math.lcm(*row[3])
            out.append((f[0], row, d, d2))
    return out


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def wrap(items, indent, width=100):
    """Lean list literal of preformatted items, wrapped at `width`."""
    lines, cur = [], indent + "["
    for n, it in enumerate(items):
        piece = it + ("," if n + 1 < len(items) else "]")
        if len(cur) + len(piece) + 1 > width and cur.strip() != "[":
            lines.append(cur.rstrip())
            cur = indent + " " + piece
        else:
            cur += ("" if cur.endswith("[") else " ") + piece
    if not items:
        cur += "]"
    lines.append(cur)
    return lines


def zname(ms):
    return " × ".join(f"ZMod {m}" for m in ms)


def row_data(row, d, d2):
    v, k, lam, ms = row
    q = math.isqrt(k - lam)
    s = math.isqrt(k + lam * (v - 1))
    assert q * q == k - lam and s * s == k + lam * (v - 1)
    e = math.lcm(*ms)
    ds = [math.gcd(m, d) for m in ms]
    es = [math.gcd(m, d2) for m in ms]
    ts = mult_group(q, e)
    return q, s, ds, es, ts, cert(ms, ds, es, ts)


WEIGHT_ROWS = {"N7804", "N18135", "N18149", "N41409", "N43628", "N48710", "N51339", "N54160",
               "N54373", "N58475"}


def exps(t, qs, e):
    """For each prime p of q, an f with p^f = t mod e."""
    out = []
    for p in qs:
        f, x = 0, 1 % e
        while x != t % e:
            x = x * p % e
            f += 1
            assert f <= e, (t, p, e)
        out.append(f)
    return out


def gens(ts, e):
    """A generating set of the group ts (mod e)."""
    out, span = [], {1 % e}
    for t in ts:
        if t in span:
            continue
        out.append(t)
        while True:
            new = {x * g % e for x in span for g in out} | span
            if new == span:
                break
            span = new
    assert span == set(ts)
    return out


def entry(x, t, qs, e):
    return f"({x}, {t}, {lean_list(exps(t, qs, e))})"


def row_lean(rid, row, d, d2):
    v, k, lam, ms = row
    q, s, ds, es, ts, classes = row_data(row, d, d2)
    assert check(row, d, d2), rid
    e = math.lcm(*ms)
    qs = primes_of(q)
    f = 1 if rid in WEIGHT_ROWS else 0
    rule = "rule 1 (K = G)" if es == ms else "rule 2"
    out = [f"/-! ### {rid}: no ({v}, {k}, {lam}) SDS in {zname(ms)} -/", "",
           f"namespace {rid}", "",
           f"/-- The {len(classes)} M-classes of `Grp {lean_list(ds)}`, {rule}. -/",
           "def classes : List Cls :="]
    items = []
    for rep, mem, groups in classes:
        ments = []
        for h in mem:
            t = next(t for t in ts if mulidx(ds, rep, t) == h)
            ments.append(entry(h, t, qs, e))
        gs = []
        for kp, bl in groups:
            bls = []
            for blk in bl:
                x0 = blk[0]
                es_ = [entry(x, next(t for t in ts if mulidx(ms, x0, t) == x), qs, e) for x in blk]
                bls.append("[" + ", ".join(es_) + "]")
            gs.append("(" + lean_list(kp) + ", [" + ", ".join(bls) + "])")
        items.append(f"⟨{rep}, [" + ", ".join(ments) + "], [" + ", ".join(gs) + "]⟩")
    body = []
    for n, it in enumerate(items):
        it = it + ("," if n + 1 < len(items) else "]")
        line = ("  [" if n == 0 else "   ") + it
        while len(line) > 100:
            cut = line.rfind(", ", 0, 99)
            body.append(line[:cut + 1])
            line = "     " + line[cut + 2:]
        body.append(line)
    out += body
    fix = [f"({t}, {lean_list(exps(t, qs, e))})" for t in gens(ts, e)]
    out += ["", f"/-- {rid}: no SDS ({v}, {k}, {lam}) in `{zname(ms)}`. -/",
            f"theorem not_hasSDS : ¬ HasSDS ({zname(ms)}) {k} {lam} :="]
    args = (f"  not_hasSDS_of_row (ms := {lean_list(ms)}) (es := {lean_list(es)}) "
            f"(ds := {lean_list(ds)}) (q := {q}) (s := {s})")
    if len(args) > 100:
        out += [f"  not_hasSDS_of_row (ms := {lean_list(ms)}) (es := {lean_list(es)})",
                f"    (ds := {lean_list(ds)}) (q := {q}) (s := {s})"]
    else:
        out.append(args)
    tail = f"    (qs := {lean_list(qs)}) (f := {f})"
    fl = wrap(fix, "    (fixTs := ")
    fl[-1] += ")"
    out += [tail] + fl
    out += ["    (classes := classes) (by decide +kernel) (by decide +kernel) _", "",
            f"end {rid}", ""]
    return "\n".join(out)


def part_lean(part, rows):
    ids = ", ".join(r[0] for r in rows)
    head = ["module", "", "public import SignedDifferenceSets.OrbitFibres", "", "/-!",
            f"# Orbit-fibre rows, part {part}", ""]
    para, cur = [], ""
    for w in (ids + ".").split(" "):
        if len(cur) + len(w) + 1 > 100:
            para.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    para.append(cur)
    head += para + ["",
                    "Each row: the M-classes of the rigid quotient `H` with their groups and blocks",
                    "(points with multipliers `t ≡ p^f`); `OFRow` and `rowCheck` by `decide +kernel`;",
                    "`OrbitFibres.not_hasSDS_of_row`. Generated by `solver/orbitfibre_rows.py`.",
                    "-/", "", "@[expose] public section", "",
                    f"namespace SignedDifferenceSets.OrbitFibreRows.{part}", "", "open OrbitFibres", ""]
    body = [row_lean(*r) for r in rows]
    tail = [f"end SignedDifferenceSets.OrbitFibreRows.{part}", ""]
    return "\n".join(head) + "\n" + "\n".join(body) + "\n" + "\n".join(tail)


if __name__ == "__main__":
    if sys.argv[1] == "stats":
        import time
        for rid, row, d, d2 in rows_of_hits():
            st = {}
            t0 = time.time()
            ok = check(row, d, d2, st)
            print(rid, row, d, d2, ok, st, round(time.time() - t0, 1), flush=True)
    elif sys.argv[1] == "gen":
        out, part, ids = sys.argv[2], sys.argv[3], sys.argv[4:]
        rows = {r[0]: r for r in rows_of_hits()}
        os.makedirs(out, exist_ok=True)
        with open(os.path.join(out, part + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(part_lean(part, [rows[i] for i in ids]))
