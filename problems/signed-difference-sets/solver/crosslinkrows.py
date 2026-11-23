"""Angle 1 of the L2 round 2 (R83): the cross-link on Fix(t). Generator of `CrossLinkRows/` for
`CrossLink.not_hasSDS_of_linkRow` (index level as `CrossLink.linkCheck`: `Grp ms` in mixed radix,
first factor most significant), and a mirror of the kernel's search.

  python solver/crosslinkrows.py probe id...                    the data and the mirror's verdict
  python solver/crosslinkrows.py rows <out dir> <Part> id...   write one part
"""
import ast
import csv
import itertools
import math
import sys
from functools import reduce


def primes(n):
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


def cyc(p, w):
    if w == 1:
        return {0}
    S, y = set(), 1 % w
    while y not in S:
        S.add(y)
        y = y * p % w
    return S


def lcm(a, b):
    return a * b // math.gcd(a, b)


class Row:
    def __init__(self, rid, ms, k, lam, t):
        self.id, self.ms, self.k, self.lam, self.t = rid, ms, k, lam, t
        self.v = math.prod(ms)
        self.n = k - lam
        self.m = math.isqrt(self.n)
        assert self.m * self.m == self.n
        self.s0 = math.isqrt(k + lam * (self.v - 1))
        assert self.s0 * self.s0 == k + lam * (self.v - 1)
        self.els = list(itertools.product(*[range(o) for o in ms]))
        self.idx = {x: i for i, x in enumerate(self.els)}
        e = reduce(lcm, ms, 1)
        M = {u for u in range(1, e) if math.gcd(u, e) == 1} if e > 1 else {1}
        for p in primes(self.m):
            M &= cyc(p, e)
        self.e, self.M = e, sorted(M)

    def mul(self, u, i):
        return self.idx[tuple((u * a) % o for a, o in zip(self.els[i], self.ms))]

    def add(self, i, j):
        return self.idx[tuple((a + b) % o for a, b, o in zip(self.els[i], self.els[j], self.ms))]

    def qidx(self, ds, i):
        r = 0
        for a, d in zip(self.els[i], ds):
            r = r * d + a % d
        return r


def closure(e, S):
    C, fr = {1 % e}, [1 % e]
    while fr:
        x = fr.pop()
        for u in S:
            y = x * u % e
            if y not in C:
                C.add(y)
                fr.append(y)
    return C


def gens(row):
    """A small generating set of M, t first (residues mod exp G)."""
    us = [row.t % row.e]
    for u in row.M:
        if len(closure(row.e, us)) == len(row.M):
            break
        if u not in closure(row.e, us):
            us.append(u)
    assert closure(row.e, us) == set(row.M)
    return us


def orbit_gcd(row, S, Fset):
    g, seen = 0, set()
    for y in S:
        if y in seen or y in Fset:
            continue
        o, z = {y}, row.mul(row.t, y)
        while z != y:
            o.add(z)
            z = row.mul(row.t, z)
        seen |= o
        g = math.gcd(g, len(o))
    return g


def self_conj(p, w):
    return w <= 2 or (w - 1) in cyc(p, w)


def data(row):
    us = gens(row)
    F = [i for i in range(row.v) if row.mul(row.t, i) == i]
    Fset = set(F)
    gG = orbit_gcd(row, range(row.v), Fset)
    cls, seen = [], set()
    for x in F:
        if x in seen:
            continue
        cl = [x]
        seen.add(x)
        i = 0
        while i < len(cl):
            for u in us:
                y = row.mul(u, cl[i])
                if y not in seen:
                    seen.add(y)
                    cl.append(y)
            i += 1
        cls.append(cl)
    ds_all = [d for d in range(2, row.e + 1) if row.e % d == 0 and
              all(self_conj(p, d) for p in primes(row.m))]
    ds_max = [d for d in ds_all if not any(d2 != d and d2 % d == 0 for d2 in ds_all)]
    quos = []
    for d in ds_max:
        ds = [math.gcd(d, o) for o in row.ms]
        K = [i for i in range(row.v) if all(a % dd == 0 for a, dd in zip(row.els[i], ds))]
        g = orbit_gcd(row, K, Fset)
        pe = []
        for p in primes(row.m):
            i = next(i for i in range(1, 400) if all((p ** i + 1) % dd == 0 for dd in ds))
            pe.append((p, i))
        quos.append(dict(d=d, ds=ds, g=g, pe=pe))

    def touch(cl):
        return sum(len({row.qidx(Q["ds"], y) for y in cl}) for Q in quos)
    cls.sort(key=lambda cl: -touch(cl))
    shifts = [g for g in F if g != 0] if gG > 1 and len(F) <= 64 else []
    return dict(us=us, F=F, gG=gG, cls=cls, quos=quos, shifts=shifts, qq=row.v // len(F))


def mirror(row, d, nodecap=10 ** 7):
    """The kernel's search (`linkCheck`), in Python: verdict per (sign, rigid choice)."""
    F, cls, quos, gG = d["F"], d["cls"], d["quos"], d["gG"]
    C = len(cls)
    pos = {}
    for i, cl in enumerate(cls):
        for x in cl:
            pos.setdefault(x, i)
    sizes = [len(cl) for cl in cls]
    nodes = [0]
    verdicts = []
    for sg in (1, -1):
        s = sg * row.s0
        optss = []
        for Q in quos:
            N = math.prod(Q["ds"])
            c = row.v // N
            Hels = list(itertools.product(*[range(x) for x in Q["ds"]]))

            def hidx(h, ds=Q["ds"]):
                r = 0
                for a, dd in zip(h, ds):
                    r = r * dd + a
                return r
            fixh = [hidx(h) for h in Hels if all(
                tuple((u * a) % dd for a, dd in zip(h, Q["ds"])) == h for u in d["us"])]
            opts = []
            for eps in (1, -1):
                num = s - eps * row.m
                if num % N == 0:
                    b = num // N
                    if abs(b) <= c and abs(b + eps * row.m) <= c:
                        opts += [(b, eps, h) for h in sorted(fixh)]
            optss.append(opts)
        for os_ in itertools.product(*optss):
            tests = [([(i, sizes[i]) for i in range(C)], s, gG)]
            for Q, o in zip(quos, os_):
                labs = []
                for x in F:
                    z = row.qidx(Q["ds"], x)
                    if z not in labs:
                        labs.append(z)
                for z in labs:
                    co = [(i, sum(1 for y in cls[i] if row.qidx(Q["ds"], y) == z)) for i in range(C)]
                    co = [(i, c_) for i, c_ in co if c_]
                    tests.append((co, o[0] + (o[1] * row.m if z == o[2] else 0), Q["g"]))
            lv = [[] for _ in range(C)]
            for te in tests:
                lv[max([p for p, _ in te[0]] + [0])].append(te)
            V = []

            def ok(te):
                val = sum(k_ * V[p] for p, k_ in te[0]) - te[1]
                return val == 0 if te[2] == 0 else val % te[2] == 0

            def leaf():
                sm = sum(sizes[i] * V[i] for i in range(C))
                if gG and (sum(sizes[i] * V[i] ** 2 for i in range(C)) - row.k) % gG:
                    return False
                for g in d["shifts"]:
                    if gG and (sum(V[pos[x]] * V[pos[row.add(x, g)]] for x in F) - row.lam) % gG:
                        return False
                return ((d["qq"] - 1) * sm * sm + (s - sm) ** 2 <=
                        (d["qq"] - 1) * (row.n + row.lam * len(F)))

            def go(p):
                nodes[0] += 1
                if nodes[0] > nodecap:
                    raise OverflowError
                if p == C:
                    return leaf()
                for o in (0, 1, -1):
                    V.append(o)
                    if all(ok(te) for te in lv[p]) and go(p + 1):
                        return True
                    V.pop()
                return False
            try:
                verdicts.append("found" if go(0) else "empty")
            except OverflowError:
                verdicts.append("cap")
    return verdicts, nodes[0]


def load(rid, t):
    for r in csv.DictReader(open("instances.csv", encoding="utf-8")):
        if r["id"] == rid:
            key = r["key"][4:-1]
            a, b = key.split(",[")
            v, k, lam = map(int, a.split(","))
            ms = [int(x) for x in b.rstrip("]").split(",")]
            return Row(rid, ms, k, lam, t)


def kill_ts():
    out = {}
    for line in open("scratch/ideator/l2c/xlink.tsv", encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if len(p) > 9 and p[7] == "kill":
            out[p[0]] = ast.literal_eval(p[9])[-1][0]
    return out


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "probe":
        T = kill_ts()
        for rid in sys.argv[2:]:
            row = load(rid, T[rid])
            d = data(row)
            ver, nodes = mirror(row, d)
            print(rid, "t", row.t, "|F|", len(d["F"]), "classes", len(d["cls"]), "gG", d["gG"],
                  "quos", [(Q["ds"], Q["g"]) for Q in d["quos"]], "us", d["us"], ver, "nodes",
                  nodes, flush=True)


# ---------------------------------------------------------------- Lean emit

def il(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fold(text, width=100):
    out = []
    for line in text.split(chr(10)):
        while len(line) > width:
            k = line.rfind(" ", 0, width - 4)
            out.append(line[:k])
            line = "    " + line[k + 1:]
        out.append(line)
    return chr(10).join(out)


def grp_type(ms):
    return " × ".join("ZMod %d" % m for m in ms)


def row_lean(row, d):
    quos = ", ".join("⟨%s, %d, [%s]⟩" % (il(Q["ds"]), Q["g"], ", ".join("(%d, %d)" % pe for pe in Q["pe"]))
                     for Q in d["quos"])
    cls = "[" + ", ".join(il(cl) for cl in d["cls"]) + "]"
    out = ["/-! ### %s: no (%d, %d, %d) SDS in %s -/" % (row.id, row.v, row.k, row.lam, grp_type(row.ms)),
           "", "namespace %s" % row.id, "",
           "/-- %s: `t = %d`, |F| = %d in %d classes, rigid quotients %s. -/" % (
               row.id, row.t, len(d["F"]), len(d["cls"]), ", ".join(il(Q["ds"]) for Q in d["quos"])),
           "theorem not_hasSDS : ¬ HasSDS (%s) %d %d :=" % (grp_type(row.ms), row.k, row.lam),
           "  not_hasSDS_of_linkRow (ms := %s) (k := %d) (lam := %d) (t := %d) (m := %d) (s0 := %d)"
           % (il(row.ms), row.k, row.lam, row.t, row.m, row.s0),
           "    (gG := %d) (qq := %d) (us := %s)" % (d["gG"], d["qq"], il(d["us"])),
           "    (cls := %s)" % cls,
           "    (quos := [%s])" % quos,
           "    (shifts := %s)" % il(d["shifts"]),
           "    (by decide +kernel) _", "", "end %s" % row.id, ""]
    return chr(10).join(out)


def n_choices(row, d, sg):
    """Number of rigid choices for the sign `sg` (as `CrossLink.choices`)."""
    s = sg * row.s0
    n = 1
    for Q in d["quos"]:
        N = math.prod(Q["ds"])
        c = row.v // N
        fix = [h for h in itertools.product(*[range(x) for x in Q["ds"]]) if all(
            tuple((u * a) % dd for a, dd in zip(h, Q["ds"])) == h for u in d["us"])]
        k = 0
        for eps in (1, -1):
            num = s - eps * row.m
            if num % N == 0:
                b = num // N
                if abs(b) <= c and abs(b + eps * row.m) <= c:
                    k += len(fix)
        n *= k
    return n


def row_lean_sliced(row, d):
    quos = ", ".join("⟨%s, %d, [%s]⟩" % (il(Q["ds"]), Q["g"], ", ".join("(%d, %d)" % pe for pe in Q["pe"]))
                     for Q in d["quos"])
    cls = "[" + ", ".join(il(cl) for cl in d["cls"]) + "]"
    head = "%s %d %d %d %d %d %d %d %s" % (il(row.ms), row.k, row.lam, row.t, row.m, row.s0, d["gG"],
                                          d["qq"], il(d["us"]))
    out = ["/-! ### %s: no (%d, %d, %d) SDS in %s -/" % (row.id, row.v, row.k, row.lam, grp_type(row.ms)),
           "", "namespace %s" % row.id, "",
           "/-- The `us`-classes of `F = Fix(%d)`. -/" % row.t, "def cls : List (List ℕ) := %s" % cls, "",
           "/-- The rigid quotients. -/", "def quos : List Quo := [%s]" % quos, "",
           "/-- The tested shifts. -/", "def shifts : List ℕ := %s" % il(d["shifts"]), "",
           "theorem pre : LinkRowPre %s cls quos shifts := by" % head, "  decide +kernel", ""]
    cases = []
    for sg, tag in ((1, "p"), (-1, "n")):
        nc = n_choices(row, d, sg)
        names = []
        for j in range(nc):
            nm = "s%s%d" % (tag, j)
            names.append(nm)
            out += ["theorem %s : onGrp %s (fun v add => searchAt %s v add %d %d %d %d %d %d %d %s cls quos"
                    % (nm, il(row.ms), il(row.ms), row.k, row.lam, row.t, row.m, row.s0, d["gG"], d["qq"],
                       il(d["us"])),
                    "    shifts (%d) %d) = true := by" % (sg, j), "  decide +kernel", ""]
        cases.append((sg, nc, names))
    out += ["/-- %s: `t = %d`, |F| = %d in %d classes, rigid quotients %s; searched by sign and rigid"
            " choice. -/" % (row.id, row.t, len(d["F"]), len(d["cls"]),
                            ", ".join(il(Q["ds"]) for Q in d["quos"])),
            "theorem not_hasSDS : ¬ HasSDS (%s) %d %d :=" % (grp_type(row.ms), row.k, row.lam),
            "  not_hasSDS_of_linkSlices pre (fun σ hσ j hj => by",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ",
            "    rcases hσ with rfl | rfl"]
    for sg, nc, names in cases:
        out += ["    · have hc : (choices %s %d %d %s quos (%d)).length = %d := by decide +kernel"
                % (il(row.ms), row.m, row.s0, il(d["us"]), sg, nc),
                "      rw [hc] at hj"]
        if nc == 0:
            out += ["      exact absurd hj (Nat.not_lt_zero _)"]
        else:
            out += ["      interval_cases j", "      exacts [%s]" % ", ".join(names)]
    out += ["    ) _", "", "end %s" % row.id, ""]
    return chr(10).join(out)


def part_lean(part, items, sliced=False):
    ids = [r.id for r, _ in items]
    head = ["module", "", "public import SignedDifferenceSets.CrossLink", "", "/-!",
            "# Cross-link rows (L2 round 2, Angle 1), part %s" % part, "", ", ".join(ids) + ".", "",
            "Each row: C9's multipliers `us ∋ t`, the `us`-classes of `F = Fix(t)`, the rigid quotients",
            "(factors, modulus on the cosets through `F`, self-conjugacy exponents) and the tested shifts;",
            "`CrossLink.not_hasSDS_of_linkRow`. Generated by `solver/crosslinkrows.py`.", "-/", "",
            "@[expose] public section", "", "namespace SignedDifferenceSets.CrossLinkRows.%s" % part, "",
            "open CrossLink", ""]
    body = [(row_lean_sliced if sliced else row_lean)(r, d) for r, d in items]
    return fold(chr(10).join(head + body + ["end SignedDifferenceSets.CrossLinkRows.%s" % part, ""]))


if __name__ == "__main__" and sys.argv[1] in ("rows", "sliced"):
    outdir, part, ids = sys.argv[2], sys.argv[3], sys.argv[4:]
    T = kill_ts()
    items = []
    for rid in ids:
        row = load(rid, T[rid])
        items.append((row, data(row)))
    with open("%s/%s.lean" % (outdir, part), "w", encoding="utf-8", newline=chr(10)) as f:
        f.write(part_lean(part, items, sliced=sys.argv[1] == "sliced"))
    print(part, " ".join(ids))
