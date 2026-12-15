"""Rows for rule F2 (orbit fibres on an enumerated image, R81) in OrbitImage.lean.

A row (v, k, lam, ms) with n = k - lam prime to v; t generates C9's group M (cyclic: M <= <p>);
H = Grp ds a coordinate quotient (ds_i | ms_i). The Lean check `OrbitImage.fCheck` runs the
coset search of C10 on the t-cycles of H with, per class, the (value, weight) table of the
t-cycle pieces of its coset in G (F1), and a weight knapsack to k along the search.
`search` mirrors it (node counts); the Lean check decides it again.
Usage: python l1brows.py scan <ids file> <out tsv> | gen <out dir> <part> <tsv> <id> ...
"""
import csv
import itertools
import math
import os
import re
import sys
import time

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


def addidx(ms, i, j):
    return encode(ms, [(x + y) % m for x, y, m in zip(decode(ms, i), decode(ms, j), ms)])


def mult_gen(n, e):
    """A generator t of C9's M (mod e) and its exponents per prime of n; None if M = 1."""
    if e == 1:
        return None
    qs = primes_of(n)
    sets = []
    for p in qs:
        s, x = set(), 1 % e
        while x not in s:
            s.add(x)
            x = x * p % e
        sets.append(s)
    M = [t for t in range(1, e) if math.gcd(t, e) == 1 and all(t in g for g in sets)]
    best = None
    for t in M:
        o, x = 1, t % e
        while x != 1 % e:
            x = x * t % e
            o += 1
        if o == len(M):
            best = t
            break
    assert best is not None, "M not cyclic"
    if len(M) == 1:
        return None
    return best


def cycles(N, f):
    """Label (smallest element of the cycle) of each point under the permutation f."""
    lab = [None] * N
    for i in range(N):
        if lab[i] is None:
            cyc, x = [i], f(i)
            while x != i:
                cyc.append(x)
                x = f(x)
            for y in cyc:
                lab[y] = i
    return lab


def dvd_lists(ms):
    return [list(d) for d in itertools.product(*[[d for d in range(1, m + 1) if m % d == 0]
                                                  for m in ms])]


class Level:
    """One level of `OrbitImage.chainRun`: H = Grp ds above the coarse Grp dp."""

    def __init__(self, v, k, lam, ms, t, ds, dp, labG):
        self.v, self.k, self.lam, self.ms, self.t, self.ds, self.dp = v, k, lam, ms, t, ds, dp
        self.n = k - lam
        self.s = math.isqrt(k + lam * (v - 1))
        self.NH = NH = math.prod(ds)
        self.c = v // NH
        labH = cycles(NH, lambda i: mulidx(ds, i, t))
        roots = [r for r in range(NH) if labH[r] == r]
        size = {r: 0 for r in roots}
        for i in range(NH):
            size[labH[i]] += 1
        order = sorted(roots, key=lambda r: -size[r])  # stable: Lean's sortedCls
        blocks = {r: {} for r in roots}
        for i in range(v):
            h = qidx(ms, ds, i)
            if h in blocks:
                blocks[h][labG[i]] = blocks[h].get(labG[i], 0) + 1
        NP = math.prod(dp)
        chks = {r: [] for r in roots}
        for hp in range(NP):
            cf = []
            for r in order:
                m = sum(1 for h in range(NH) if qidx(ds, dp, h) == hp and labH[h] == r)
                if m:
                    cf.append((r, m))
            last = cf[-1][0] if cf else 0
            if last in chks:
                chks[last].append((hp, cf))
        self.cls = []
        for r in order:
            tab = {(0, 0)}
            for b in blocks[r].values():
                tab = tab | {(y + b, w + b) for y, w in tab} | {(y - b, w + b) for y, w in tab}
            rows = {}
            for y, w in tab:
                rows.setdefault(y, set()).add(w)
            self.cls.append((r, size[r], rows, chks[r]))
        self.labH = labH
        self.shifts = [[addidx(ds, h, g) for h in range(NH)] for g in range(1, NH)]

    def search(self, Z, nxt, nodes, cap):
        """Calls nxt(Y) for every surviving image Y (vector on H)."""
        C, k, s = self.c, self.k, self.s
        QN = self.n + self.lam * C
        T = self.lam * C
        cls = self.cls
        NH, labH = self.NH, self.labH

        def go(j, rem, su, sq, acc, vals):
            nodes[0] += 1
            if nodes[0] > cap:
                raise OverflowError
            if j == len(cls):
                if su == s and sq == QN and k in acc:
                    Y = [vals[labH[h]] for h in range(NH)]
                    if all(sum(Y[h] * Y[sh[h]] for h in range(NH)) == T for sh in self.shifts):
                        nxt(Y)
                return
            r, z, rows, chks = cls[j]
            R = rem - z
            for y in sorted(rows):
                su2, sq2 = su + z * y, sq + z * y * y
                if sq2 > QN or abs(s - su2) > C * R:
                    continue
                e = s - su2
                if e * e > R * (QN - sq2):
                    continue
                acc2 = {a + z * w for a in acc for w in rows[y] if k - C * R <= a + z * w <= k}
                if not acc2:
                    continue
                vals[r] = y
                if all(sum(m * vals[q] for q, m in cf) == Z[hp] for hp, cf in chks):
                    go(j + 1, R, su2, sq2, acc2, vals)
                del vals[r]

        go(0, NH, 0, 0, {0}, {})


def chain_check(v, k, lam, ms, t, dss, cap):
    """Mirror of f2Check: (killed, nodes, survivors of the last level)."""
    labG = cycles(v, lambda i: mulidx(ms, i, t))
    s = math.isqrt(k + lam * (v - 1))
    levels, dp = [], [1] * len(ms)
    for ds in dss:
        levels.append(Level(v, k, lam, ms, t, ds, dp, labG))
        dp = ds
    nodes, surv = [0], [0]

    def run(i, Z):
        if i == len(levels):
            surv[0] += 1
            return
        levels[i].search(Z, lambda Y: run(i + 1, Y), nodes, cap)

    run(0, [s])
    return surv[0] == 0, nodes[0], surv[0]


def prime_paths(ds):
    """Chains from the trivial quotient to ds, one prime factor at a time (two orders)."""
    steps = []
    for j, d in enumerate(ds):
        for p in primes_of(d):
            e = d
            while e % p == 0:
                steps.append((j, p))
                e //= p
    out = []
    for order in (steps, steps[::-1], sorted(steps, key=lambda x: x[1]),
                  sorted(steps, key=lambda x: -x[1])):
        cur, path = [1] * len(ds), []
        for j, p in order:
            cur = cur[:]
            cur[j] *= p
            path.append(cur)
        if path not in out:
            out.append(path)
    return out


def load_rows():
    inst = {r["id"]: r for r in csv.DictReader(open(os.path.join(WT, "instances.csv"), encoding="utf-8"))}
    return inst


def scan(ids, out, cap):
    inst = load_rows()
    with open(out, "a", encoding="utf-8") as fh:
        for rid in ids:
            v, k, lam, ms = parse(inst[rid]["key"])
            n = k - lam
            e = math.lcm(*ms)
            t = mult_gen(n, e) if math.gcd(v, n) == 1 else None
            if t is None:
                fh.write(f"{rid}\tskip\n")
                fh.flush()
                continue
            best = None
            for ds in sorted(dvd_lists(ms), key=lambda d: math.prod(d)):
                NH = math.prod(ds)
                if NH == 1 or NH == v or NH > 120:
                    continue
                for dss in [[ds]] + prime_paths(ds):
                    try:
                        ok, nodes, _ = chain_check(v, k, lam, ms, t, dss, cap)
                    except OverflowError:
                        continue
                    if ok and (best is None or nodes < best[1]):
                        best = (dss, nodes)
                if best is not None and best[1] < 5000:
                    break
            fh.write(f"{rid}\t{ms}\t{t}\t{best}\n")
            fh.flush()


if __name__ == "__main__":
    if sys.argv[1] == "scan":
        ids = [ln.split("\t")[0].strip() for ln in open(sys.argv[2], encoding="utf-8") if ln.strip()]
        scan(ids, sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 2 * 10 ** 6)


def exps(t, qs, e):
    """For each prime p of n, an f with p^f = t mod e."""
    out = []
    for p in qs:
        f, x = 0, 1 % e
        while x != t % e:
            x = x * p % e
            f += 1
            assert f <= e, (t, p, e)
        out.append(f)
    return out


def zname(ms):
    return " × ".join(f"ZMod {m}" for m in ms)


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def row_lean(rid, v, k, lam, ms, t, dss):
    n = k - lam
    s = math.isqrt(k + lam * (v - 1))
    qs = primes_of(n)
    fs = exps(t, qs, math.lcm(*ms))
    lam_s = f"({lam})" if lam < 0 else str(lam)
    dl = "[" + ", ".join(lean_list(d) for d in dss) + "]"
    return "\n".join([
        f"/-- {rid}: no ({v}, {k}, {lam}) SDS in `{zname(ms)}`. -/",
        f"theorem {rid}.not_hasSDS : ¬ HasSDS ({zname(ms)}) {k} {lam_s} :=",
        f"  not_hasSDS_of_f2Row (ms := {lean_list(ms)}) (s := {s}) (qs := {lean_list(qs)}) (t := {t})",
        f"    (fs := {lean_list(fs)}) (dss := {dl})",
        "    (by decide +kernel) (by decide +kernel) _", ""])


def part_lean(part, rows):
    ids = ", ".join(r[0] for r in rows)
    para, cur = [], ""
    for w in (ids + ".").split(" "):
        if len(cur) + len(w) + 1 > 100:
            para.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    para.append(cur)
    head = ["module", "", "public import SignedDifferenceSets.OrbitImage", "", "/-!",
            f"# Rule F2 rows (orbit fibres on an enumerated image), {part}", ""] + para + [
            "", "Each row: the multiplier `t`, its exponents, the chain of coordinate quotients;",
            "`F2Row` and `f2Check` by `decide +kernel`; `OrbitImage.not_hasSDS_of_f2Row`.",
            "Generated by `solver/l1brows.py`.", "-/", "", "@[expose] public section", "",
            f"namespace SignedDifferenceSets.OrbitImageRows.{part}", "", "open OrbitImage", ""]
    body = [row_lean(*r) for r in rows]
    return "\n".join(head + body + [f"end SignedDifferenceSets.OrbitImageRows.{part}", ""])


def load_chains(paths):
    import ast
    out = {}
    for p in paths:
        for ln in open(p, encoding="utf-8"):
            f = ln.rstrip("\n").split("\t")
            if len(f) < 4 or f[3] == "None":
                continue
            b = ast.literal_eval(f[3])
            out[f[0]] = (ast.literal_eval(f[1]), int(f[2]), b[0], b[1])
    return out


def gen(outdir, part, tsvs, ids):
    inst = load_rows()
    ch = load_chains(tsvs)
    rows = []
    for rid in ids:
        v, k, lam, ms = parse(inst[rid]["key"])
        ms2, t, dss, _ = ch[rid]
        assert ms2 == ms
        ok, _, _ = chain_check(v, k, lam, ms, t, dss, 10 ** 8)
        assert ok, rid
        rows.append((rid, v, k, lam, ms, t, dss))
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, part + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(part_lean(part, rows))


if __name__ == "__main__" and sys.argv[1] == "gen":
    tsvs = sys.argv[4].split(",")
    gen(sys.argv[2], sys.argv[3], tsvs, sys.argv[5:])


EVIDENCE = ("R81 rule F2 (orbit fibres on an enumerated image): C9 multiplier-fixed translate "
            "(t generates M), coset sums and weights on a chain of coordinate quotients; per coset "
            "the F1 table of its t-cycle pieces, weights add to k, squares and correlations (C3), "
            "coarse fibre sums; no image survives the last level (OrbitImage.f2Check); ")


def settle(part, ids, out):
    with open(out, "a", encoding="utf-8", newline="\n") as fh:
        for rid in ids:
            fh.write(f"{rid}\tnone\t{EVIDENCE}lean/SignedDifferenceSets/OrbitImageRows/{part}.lean\t"
                     f"SignedDifferenceSets.OrbitImageRows.{part}.{rid}.not_hasSDS\n")


if __name__ == "__main__" and sys.argv[1] == "settle":
    settle(sys.argv[2], sys.argv[4:], sys.argv[3])
