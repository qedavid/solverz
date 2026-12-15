"""Lean certificates for the search round's lattice-closing kills (H136): the orbit vector of C9's
t-fixed translate, the mod-q split per pair of character classes (C24, ModQSplit's periods),
each branch closed by a packed lattice enumeration (`lean/SignedDifferenceSets/OrbitLattice.lean`).

`orblatrows.py plan <id>...`: per row the classes, the tree and the enumeration sizes.
`orblatrows.py write <folder> <module> <id>...`: one Lean module with the rows' certificates.

Mirrors the kernel: orbits of x ↦ t x on ZMod v (`ModQSplit.labelOK`), one irreducible factor f per
pair of classes with constant periods ρ (`ModQSplit.pairOK`), rows (ρ, negRow ρ), the echelon form
mod q (`QuotSplit.rref`), generators Γ (`QuotSplit.gammaRow`), an LLL basis B of the weighted
lattice with C (Γ = C B), the exact LDLᵀ, integer levels, the search (`OrbitLattice.go`).
Untrusted: Lean rechecks everything. Standard library and numpy (floating LLL only).
"""
import csv
import os
import random
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quotsplitrows as QS  # noqa: E402  (polynomials over F_q, rref, gamma)

ROOT = Path(__file__).resolve().parent.parent
ALPHA = float(os.environ.get("OL_ALPHA", 2.0))     # close a node when enum ops <= ALPHA * lattice ops
NODE_CAP = int(os.environ.get("OL_NODE_CAP", 200_000))  # enumeration cap when closing is forced
SEARCH = os.environ.get("OL_SEARCH", "go")            # the kernel's search: `goI` (incremental) or `go`
NODE_OPS_PER_LEVEL = 4                                 # `goI`: per node, per level below


def lcm(a, b):
    return a // gcd(a, b) * b


def prime_factors(m):
    return QS.prime_factors(m)


def mult_order(q, m):
    return QS.mult_order(q, m)


# ---------- the row ----------

def parse_key(key):
    inner = key[4:-1]
    vkl, shape = inner.split(",[")
    v, k, lam = map(int, vkl.split(","))
    return v, k, lam, [int(x) for x in shape.rstrip("]").split(",")]


def load_keys():
    return {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}


def multiplier(v, n, q):
    """The smallest t ≡ q (mod v) form: t = q if q is a power of every prime p | n mod v."""
    t = q % v
    for p in prime_factors(n):
        pw, x, ok = set(), 1, False
        for _ in range(v):
            x = x * p % v
            if x == t:
                ok = True
                break
        if not ok:
            return None
    return q


def orbits(v, t):
    lab, exp, reps = [None] * v, [0] * v, []
    for y in range(v):
        if lab[y] is not None:
            continue
        c = len(reps)
        reps.append(y)
        x, e = y, 0
        while lab[x] is None:
            lab[x], exp[x] = c, e
            x, e = x * t % v, e + 1
    return lab, exp, reps


def period_pass(q, fl, labs, r):
    """`ModQSplit.periodPass` from T = 1: (X^v mod f, per orbit Σ X^y)."""
    d = len(fl)
    T = [1] + [0] * (d - 1)
    acc = [[0] * d for _ in range(r)]
    for c in labs:
        acc[c] = [(a + b) % q for a, b in zip(acc[c], T)]
        T = QS.mul_x(q, fl, T)
    return T, acc


def minpoly_of_power(q, P, j, f):
    """Minimal polynomial over F_q of X^j mod P (degree f), constant first, leading 1."""
    b = QS.ppowmod([0, 1], j, P, q)
    conj = [b]
    for _ in range(f - 1):
        conj.append(QS.ppowmod(conj[-1], q, P, q))
    poly = [[1]]
    for cj in conj:
        neg = QS.pmod([(-x) % q for x in cj], P, q)
        new = [[] for _ in range(len(poly) + 1)]
        for i, co in enumerate(poly):
            new[i + 1] = QS.padd(new[i + 1], co, q)
            new[i] = QS.padd(new[i], QS.pmod(QS.pmul(co, neg, q), P, q), q)
        poly = new
    out = []
    for co in poly:
        assert len(co) <= 1
        out.append(co[0] if co else 0)
    assert out[-1] == 1 and len(out) == f + 1
    return out


def neg_row(r, rho, nidx):
    return [sum(rho[c] for c in range(r) if nidx[c] == cp) for cp in range(r)]


class Row:
    def __init__(self, rid, key, q, seed=1):
        self.id, self.key = rid, key
        v, k, lam, shape = parse_key(key)
        assert shape == [v], "cyclic rows only"
        self.v, self.k, self.lam = v, k, lam
        self.n = k - lam
        self.q = q
        assert self.n % q == 0 and gcd(v, self.n) == 1
        s2 = k + lam * (v - 1)
        self.s = isqrt(s2)
        assert self.s * self.s == s2
        self.t = multiplier(v, self.n, q)
        assert self.t is not None, "q is not a multiplier"
        self.labs, self.exps, self.reps = orbits(v, self.t)
        self.r = len(self.reps)
        self.w = [0] * self.r
        for c in self.labs:
            self.w[c] += 1
        self.nidx = [self.labs[(v - rep) % v] for rep in self.reps]
        self.W = isqrt(k) + 1
        self.pairs_setup(random.Random(seed))

    def pairs_setup(self, rng):
        v, q = self.v, self.q
        seen, cls = set(), []
        for j in range(1, v):
            if j in seen:
                continue
            orb, x = [], j
            while x not in orb:
                orb.append(x)
                x = x * q % v
            neg = (v - j) % v
            for x in orb:
                seen.add(x)
            selfinv = neg in orb
            if not selfinv:
                xx = neg
                while xx not in seen:
                    seen.add(xx)
                    xx = xx * q % v
            cls.append((j, len(orb), selfinv))
        Ps = {}
        self.fls, self.rhos, self.selfinv = [], [], []
        for j, f, si in cls:
            m = v // gcd(j, v)
            if m not in Ps:
                Ps[m] = QS.cyclo_factor(m, q, rng)
            P = Ps[m]
            # ζ = X mod P has order m; the character x ↦ ζ_j^x with ζ_j = ζ^(j / (v/m))
            jj = j // (v // m)
            fl = minpoly_of_power(q, P, jj, f)[:-1]
            T, acc = period_pass(q, fl, self.labs, self.r)
            assert T == [1] + [0] * (f - 1), "X^v != 1"
            assert all(all(x == 0 for x in a[1:]) for a in acc), "periods not constant"
            rho = [a[0] for a in acc]
            assert sum(rho) % q == 0
            self.fls.append(fl)
            self.rhos.append(rho)
            self.selfinv.append(si)
        self.prs = [(rho, neg_row(self.r, rho, self.nidx)) for rho in self.rhos]
        for (a, b), si in zip(self.prs, self.selfinv):
            assert (a == b) == si or not si

    def order_pairs(self):
        """Self-inverse pairs first (forced), then the rest; the first pair takes its E side."""
        # cheapest periods first: RowOK's periodPass costs v·(f + r) per listed pair
        idx = sorted(range(len(self.prs)), key=lambda i: len(self.fls[i]))
        non = [i for i in idx if self.prs[i][0] != self.prs[i][1]]
        same = [i for i in idx if self.prs[i][0] == self.prs[i][1]]
        order = non[:1] + same + non[1:]
        self.fls = [self.fls[i] for i in order]
        self.rhos = [self.rhos[i] for i in order]
        self.prs = [self.prs[i] for i in order]
        self.selfinv = [self.selfinv[i] for i in order]


# ---------- lattices ----------

def lll_weighted(G0, w, W, delta=0.99):
    """Floating LLL of the rows of G0 in the metric Σ w_c y_c² + W² (Σ w_c y_c)²; returns (B, Tinv)
    with B = T G0 exactly and Tinv = T⁻¹."""
    n = len(G0)
    b = [list(map(int, r)) for r in G0]
    Ti = [[int(i == j) for j in range(n)] for i in range(n)]
    sw = np.sqrt(np.array(w, dtype=float))
    wv = np.array(w, dtype=float)

    def emb(rows):
        M = np.array(rows, dtype=float)
        return np.hstack([M * sw, (W * (M @ wv))[:, None]])

    def gso():
        M = emb(b)
        mu = np.zeros((n, n))
        Bn = np.zeros(n)
        Bs = np.zeros_like(M)
        for i in range(n):
            vv = M[i].copy()
            for j in range(i):
                mu[i, j] = M[i] @ Bs[j] / Bn[j]
                vv -= mu[i, j] * Bs[j]
            Bs[i] = vv
            Bn[i] = vv @ vv
        return mu, Bn

    mu, Bn = gso()
    k, swaps = 1, 0
    while k < n:
        for j in range(k - 1, -1, -1):
            rr = int(round(mu[k, j]))
            if rr:
                b[k] = [x - rr * y for x, y in zip(b[k], b[j])]
                for row in Ti:
                    row[j] += rr * row[k]
                mu[k, :j] -= rr * mu[j, :j]
                mu[k, j] -= rr
        if Bn[k] >= (delta - mu[k, k - 1] ** 2) * Bn[k - 1]:
            k += 1
            continue
        b[k], b[k - 1] = b[k - 1], b[k]
        for row in Ti:
            row[k], row[k - 1] = row[k - 1], row[k]
        swaps += 1
        if swaps % 64 == 0:
            mu, Bn = gso()
        else:
            m = mu[k, k - 1]
            Bnew = Bn[k] + m * m * Bn[k - 1]
            mu[k, k - 1] = m * Bn[k - 1] / Bnew
            Bn[k] = Bn[k - 1] * Bn[k] / Bnew
            Bn[k - 1] = Bnew
            tmp = mu[k, :k - 1].copy()
            mu[k, :k - 1] = mu[k - 1, :k - 1]
            mu[k - 1, :k - 1] = tmp
            for i in range(k + 1, n):
                tt = mu[i, k]
                mu[i, k] = mu[i, k - 1] - m * tt
                mu[i, k - 1] = tt + mu[k, k - 1] * mu[i, k]
        k = max(k - 1, 1)
    return b, Ti


def ldl_levels(B, w, W, s, k):
    """Exact LDLᵀ of Q(x) = Σ_c w_c (xB)_c² + W² (Σ w (xB) − s)²; integer levels (a, tail, g, Ω'),
    the scale Δ, E0 = Δ R0 and the budget Δ k − E0."""
    n = len(B)
    S = [sum(wc * x for wc, x in zip(w, row)) for row in B]
    G = [[Fr(sum(wc * x * y for wc, x, y in zip(w, B[i], B[j])) + W * W * S[i] * S[j])
          for j in range(n)] for i in range(n)]
    u = [Fr(W * W * s * S[i]) for i in range(n)]
    rows = []
    for i in range(n):
        mu = []
        for j in range(i):
            rj = rows[j]
            mu.append((G[i][j] - sum(mu[l] * rj[0][l] * rows[l][1] for l in range(j))) / rj[1])
        D = G[i][i] - sum(mu[l] * mu[l] * rows[l][1] for l in range(i))
        assert D > 0
        c = (u[i] - sum(mu[l] * rows[l][2] * rows[l][1] for l in range(i))) / D
        rows.append((mu, D, c))
    lv = []
    for l in range(n):
        col = [rows[l + 1 + t][0][l] for t in range(n - l - 1)]
        a = rows[l][2].denominator
        for m in col:
            a = lcm(a, m.denominator)
        om = rows[l][1] / (a * a)
        tail = [int(m * a) for m in col]
        g = rows[l][2] * a
        assert g.denominator == 1
        lv.append([a, tail, int(g), om])
    R0 = Fr(W * W * s * s) - sum(r[1] * r[2] * r[2] for r in rows)
    Dl = R0.denominator
    for L in lv:
        Dl = lcm(Dl, L[3].denominator)
    for L in lv:
        L[3] = int(L[3] * Dl)
    E0 = R0 * Dl
    assert E0.denominator == 1
    return lv, Dl, int(E0), Dl * k - int(E0)


class Cap(Exception):
    pass


def enum(lv, bud0, cap, leaf=None):
    """`OrbitLattice.go`, node for node (levels bottom first here); returns (nodes, ops, zero leaves)."""
    n = len(lv)
    x = [0] * n
    st = {"nodes": 0, "ops": 0}
    zl = []

    def go(l, bud):
        if l < 0:
            if bud == 0:
                zl.append(list(x))
            return
        a, tail, g, om = lv[l]
        base = sum(t * x[l + 1 + i] for i, t in enumerate(tail)) - g
        x0 = -(base // a)
        for start, step in ((x0, 1), (x0 - 1, -1)):
            v = start
            while True:
                wv = a * v + base
                c = om * wv * wv
                if bud < c:
                    break
                st["nodes"] += 1
                st["ops"] += (NODE_OPS_PER_LEVEL * l if SEARCH == "goI" else
                              2 * len(lv[l - 1][1]) if l > 0 else 0) + 12
                if st["nodes"] > cap:
                    raise Cap
                x[l] = v
                go(l - 1, bud - c)
                v += step
        x[l] = 0

    go(n - 1, bud0)
    return st["nodes"], st["ops"], zl


def lattice_ops(n, r):
    """Kernel ops of one branch's checks (calibrate against measurements)."""
    return 24 * r * r  # measured: ~1.5 s per branch setup at r = 21 (0.14 ms per op)


class Plan:
    def __init__(self, row):
        self.row = row
        self.closed = []   # (acc indices, B, C, lv, D, E0, bud, nodes)
        self.ops = 0

    def acc_rows(self, acc):
        out = []
        for i, side in acc:
            out.append(self.row.prs[i][side])
        return out

    def node(self, acc, depth, force=False):
        row = self.row
        q, r = row.q, row.r
        rows = self.acc_rows(acc)
        E = QS.rref(q, r, rows)
        Gm = QS.gamma(q, r, E)
        B, C = lll_weighted(Gm, row.w, row.W)
        for i in range(r):
            assert [sum(C[i][l] * B[l][kk] for l in range(r)) for kk in range(r)] == Gm[i]
        lv, D, E0, bud = ldl_levels(B, row.w, row.W, row.s, row.k)
        lops = lattice_ops(r, r)
        last = depth == len(row.prs)
        cap = NODE_CAP if last or force else max(50, int(ALPHA * lops / (r + 12)))
        try:
            nodes, eops, zl = enum(lv, bud, cap)
        except Cap:
            return None
        for xs in zl:
            y = [sum(xs[i] * B[i][c] for i in range(r)) for c in range(r)]
            assert not self.valid(y), "a valid orbit vector"
        self.closed.append((list(acc), B, C, lv, D, E0, bud, nodes, zl))
        self.ops += lops + eops
        return nodes

    def valid(self, y):
        row = self.row
        if any(abs(a) > 1 for a in y):
            return False
        if sum(wc * a * a for wc, a in zip(row.w, y)) != row.k:
            return False
        if sum(wc * a for wc, a in zip(row.w, y)) != row.s:
            return False
        D = [y[c] for c in row.labs]
        v = row.v
        for g in range(1, v):
            if sum(D[x] * D[(x + g) % v] for x in range(v)) != row.lam:
                return False
        return True

    def build(self):
        """The tree: pair 0 E side fixed; forced pairs (equal sides) taken; others branch."""
        row = self.row
        self.tree = self.walk([(0, 0)], 1)
        return self.tree

    def walk(self, acc, depth):
        """A node (acc_in, depth_in, forced, body): forced pairs taken, then body ("close", k) with
        k the index into `closed`, or ("split", child A, child B)."""
        row = self.row
        acc_in, depth_in = list(acc), depth
        while depth < len(row.prs) and row.prs[depth][0] == row.prs[depth][1]:
            acc = acc + [(depth, 0)]
            depth += 1
        forced = depth - depth_in
        res = self.node(acc, depth)
        if res is None and depth == len(row.prs):
            res = self.node(acc, depth, force=True)
            assert res is not None, "enumeration over the cap at the last level"
        if res is not None:
            return (acc_in, depth_in, forced, ("close", len(self.closed) - 1))
        a = self.walk(acc + [(depth, 0)], depth + 1)
        b = self.walk(acc + [(depth, 1)], depth + 1)
        return (acc_in, depth_in, forced, ("split", a, b))


# ---------- Lean output ----------

def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def wrap(text, width=98, indent="    "):
    """Break a long line at ', ' so every line stays within the linter's 100 characters."""
    out = []
    for raw in text.split("\n"):
        line = ""
        for tok in raw.split(", "):
            piece = tok if not line else line + ", " + tok
            if len(piece) > width and line:
                out.append(line + ",")
                line = indent + tok
            else:
                line = piece
        out.append(line)
    return "\n".join(out)


CHUNK = 80


def big(x):
    """An integer literal; one with more than 80 digits through `ModQSplit.ofLimbs80`, whose limbs
    `wrap` can put on separate lines."""
    if len(str(abs(x))) <= CHUNK:
        return str(x)
    digs, parts = str(abs(x)), []
    while digs:
        parts.append(str(int(digs[-CHUNK:])))
        digs = digs[:-CHUNK]
    expr = "((ModQSplit.ofLimbs80\n      " + lst(reversed(parts)) + " : ℕ) : ℤ)"
    return f"(-{expr})" if x < 0 else expr


def bignat(x):
    """A natural literal; one with more than 80 digits through `ModQSplit.ofLimbs80`."""
    assert x >= 0
    if len(str(x)) <= 40:
        return str(x)
    digs, parts = str(x), []
    while digs:
        parts.append(str(int(digs[-CHUNK:])))
        digs = digs[:-CHUNK]
    return "(ModQSplit.ofLimbs80\n      " + lst(reversed(parts)) + ")"


def pack_one(xs, base, off):
    n = 0
    for x in reversed(xs):
        n = n * base + (x + off)
    return n


def packed_rows(rows):
    """Rows of one length as `QuotSplit.unpackRows base off len [N…]` (few literals to elaborate)."""
    m = max(abs(x) for r in rows for x in r)
    base, off, h = 2 * m + 1, m, len(rows[0])
    assert all(len(r) == h for r in rows)
    return f"QuotSplit.unpackRows {base} {off} {h}\n    " + lst([bignat(pack_one(r, base, m)) for r in rows])


def lvl_lit_packed(L):
    a, tail, g, om = L
    if not tail:
        return f"⟨{big(a)}, [], {big(g)}, {big(om)}⟩"
    m = max(abs(x) for x in tail)
    base = 2 * m + 1
    tl = f"QuotSplit.unpackRow {base} {m} {len(tail)} {bignat(pack_one(tail, base, m))}"
    return f"⟨{big(a)}, {tl}, {big(g)}, {big(om)}⟩"


def lvl_lit(L):
    a, tail, g, om = L
    return f"⟨{big(a)}, {lst([big(t) for t in tail])}, {big(g)}, {big(om)}⟩"


def corr(row, Dl, g):
    v = row.v
    return sum(Dl[x] * Dl[(x + g) % v] for x in range(v))


def leaf_shifts(row, pl):
    """Shifts g whose correlation fails at every zero-budget leaf in the box with the right sums."""
    gs = []
    for c in pl.closed:
        B, zl = c[1], c[8]
        for xs in zl:
            y = [sum(xs[i] * B[i][cc] for i in range(row.r)) for cc in range(row.r)]
            if any(abs(a) > 1 for a in y):
                continue
            Dl = [y[cc] for cc in row.labs]
            if any(corr(row, Dl, g) != row.lam for g in gs):
                continue
            gs.append(next(g for g in range(1, row.v) if corr(row, Dl, g) != row.lam))
    return gs or [1]


def x_bits(row, B, C, lv, D, E0):
    """X = 2^m with every packed entry below X / 2 (the kernel's bounds)."""
    S = [sum(wc * x for wc, x in zip(row.w, b)) for b in B]
    MB = max([abs(x) for b in B for x in b] + [abs(row.W * Si) for Si in S] + [abs(row.W * row.s)])
    MT = max([abs(L[0]) for L in lv] + [abs(L[2]) for L in lv] + [abs(t) for L in lv for t in L[1]])
    b1 = 2 * D * (sum(row.w) + 1) * MB * MB
    b2 = 2 * (sum(L[3] for L in lv) * MT * MT + abs(E0))
    b3 = 2 * max(row.q, max(abs(x) for c in C for x in c) + 1)
    b4 = 2 * MB * max(sum(abs(x) for x in c) for c in C)
    return max(b1, b2, b3, b4).bit_length() + 1


def zacc(acc):
    return lst([f"z{i}{'ab'[s]}" for i, s in reversed(acc)])


def emit_row(row, pl, name):
    """One row: data, `row_ok`, branches, the tree and the row theorem (inside `namespace name`)."""
    q, v = row.q, row.v
    # only the pairs the tree uses (RowOK checks each listed pair's periods: v·(f + r) list steps)
    np_ = max(max(i for i, _ in c[0]) + 1 for c in pl.closed)
    gs = leaf_shifts(row, pl)
    zp = lambda d: lst([f"(z{i}a, z{i}b)" for i in range(d, np_)])
    okB = f"(okRow {v} ({row.lam} : ℤ) labs gs)"
    kk = f"(({row.k} : ℕ) : ℤ)"
    L = [f"namespace {name}\n",
         f"/-- `{q}` is prime. -/\ntheorem prime_q : Fact (Nat.Prime {q}) := ⟨by norm_num⟩\n",
         "attribute [local instance] prime_q\n",
         "/-- The orbit of each `y < v`. -/\n" + wrap(f"def labs : List ℕ := {lst(row.labs)}") + "\n",
         "/-- `y = t^e · rep` with these `e`. -/\n" + wrap(f"def exps : List ℕ := {lst(row.exps)}") + "\n",
         "/-- The orbit representatives. -/\n" + wrap(f"def reps : List ℕ := {lst(row.reps)}") + "\n"]
    for i in range(np_):
        L.append(f"/-- Pair {i}: `f` below its leading `1`. -/\n"
                 + wrap(f"def f{i} : List ℕ := {lst(row.fls[i])}") + "\n")
        L.append(f"/-- Pair {i}: the periods. -/\n" + wrap(f"def rho{i} : List ℕ := {lst(row.rhos[i])}") + "\n")
        L.append(f"/-- Pair {i}: the periods of the inverse. -/\n"
                 + wrap(f"def nrho{i} : List ℕ := {lst(row.prs[i][1])}") + "\n")
        L.append(f"/-- Pair {i} over `ℤ`. -/\n" + wrap(f"def z{i}a : List ℤ := {lst(row.prs[i][0])}") + "\n")
        L.append(f"/-- Pair {i} over `ℤ`. -/\n" + wrap(f"def z{i}b : List ℤ := {lst(row.prs[i][1])}") + "\n")
    L.append("/-- Every pair's `f`. -/\n" + wrap(f"def fls : List (List ℕ) := {lst([f'f{i}' for i in range(np_)])}") + "\n")
    L.append("/-- Every pair's periods. -/\n"
             + wrap(f"def rhos : List (List ℕ) := {lst([f'rho{i}' for i in range(np_)])}") + "\n")
    L.append("/-- The pairs after pair 0. -/\n"
             + wrap("def prs : List (List ℕ × List ℕ) := " + lst([f"(rho{i}, nrho{i})" for i in range(1, np_)])) + "\n")
    L.append("/-- The orbit sizes. -/\n" + wrap(f"def w : List ℤ := {lst(row.w)}") + "\n")
    L.append(f"/-- Shifts tested at the leaves. -/\ndef gs : List ℕ := {lst(gs)}\n")
    L.append(f"/-- The row's arithmetic and orbits. -/\ntheorem row_base : ModQSplit.RowOK {v} {row.k} "
             f"({row.lam} : ℤ) {row.t} {q} labs exps reps [] [] [] := by\n  decide +kernel\n")
    for i in range(np_):
        L.append(f"/-- Pair {i}'s periods. -/\ntheorem pair{i} : ModQSplit.pairOK {q} reps.length labs f{i} "
                 f"rho{i} = true := by\n  decide +kernel\n")
    simps = ", ".join(f"pair{i}" for i in range(np_))
    L.append(f"/-- The row's arithmetic, orbits and periods. -/\ntheorem row_ok : ModQSplit.RowOK {v} {row.k} "
             f"({row.lam} : ℤ) {row.t} {q} labs exps reps fls rhos\n    ((rho0, nrho0) :: prs) :=\n"
             "  rowOK_of_parts row_base rfl\n"
             + wrap("    (by simp only [fls, rhos, List.zip_cons_cons, List.zip_nil_left, List.all_cons, "
                    f"List.all_nil, {simps}, Bool.and_true])", indent="      ") + "\n"
             "    (by decide +kernel)\n")
    L.append("/-- The orbit sizes count the labels. -/\ntheorem w_ok : wts reps.length labs = w := by\n"
             "  decide +kernel\n")
    L.append("/-- The pairs over `ℤ`. -/\ntheorem prs_ok : (prs.map fun p => (p.1.map ((↑) : ℕ → ℤ),\n"
             "    p.2.map ((↑) : ℕ → ℤ))) =\n" + wrap("    " + zp(1)) + " := by\n  decide +kernel\n")
    L.append("/-- Pair 0's first row over `ℤ`. -/\ntheorem p0_ok : rho0.map ((↑) : ℕ → ℤ) = z0a := by\n"
             "  decide +kernel\n")
    L.append(f"/-- The leaf test. -/\nabbrev P : List ℤ → Prop := fun y => y.length = reps.length ∧\n"
             f"  okFull w {kk} ({row.s} : ℤ) {okB} y = true\n")
    for bi, c in enumerate(pl.closed):
        acc, B, C, lv, D, E0, bud, nodes, zl = c
        X = 1 << x_bits(row, B, C, lv, D, E0)
        depth = max(i for i, _ in acc) + 1
        L.append(f"/-- Branch {bi}: the basis. -/\n" + wrap(f"def B{bi} : List (List ℤ) := {packed_rows(B)}") + "\n")
        L.append(f"/-- Branch {bi}: `Γ = C B`. -/\n" + wrap(f"def C{bi} : List (List ℤ) := {packed_rows(C)}") + "\n")
        L.append(f"/-- Branch {bi}: the levels, top first. -/\n"
                 + wrap(f"def lv{bi} : List Lvl := {lst([lvl_lit_packed(x) for x in reversed(lv)])}") + "\n")
        L.append(f"/-- Branch {bi} ({nodes} search nodes). -/\n"
                 + wrap(f"theorem b{bi} : TC {q} P {zp(depth)} {zacc(acc)} :=") + "\n"
                 + f"  tc_close (bc_of_branchOK (q := {q}) (h := reps.length)\n"
                 + f"    (X := ((2 ^ {X.bit_length() - 1} : ℕ) : ℤ)) (W := {row.W}) (s := ({row.s} : ℤ))\n"
                 + f"    (k := {kk})\n"
                 + wrap(f"    (D := {big(D)})", indent="      ") + "\n"
                 + wrap(f"    (E0 := {big(E0)})", indent="      ") + "\n"
                 + f"    (w := w) (okB := {okB})\n"
                 + wrap(f"    (acc := {zacc(acc)})", indent="      ") + "\n"
                 + f"    (B := B{bi}) (C := C{bi}) (lv := lv{bi}) (by decide +kernel))\n")
    cnt = [0]

    def fresh():
        cnt[0] += 1
        return f"t{cnt[0] - 1}"

    def go(nd):
        acc_in, d_in, forced, body = nd
        acc = acc_in + [(d_in + j, 0) for j in range(forced)]
        d = d_in + forced
        if body[0] == "close":
            th = f"b{body[1]}"
        else:
            ta, tb = go(body[1]), go(body[2])
            th = fresh()
            L.append(f"/-- Split at pair {d}. -/\n" + wrap(f"theorem {th} : TC {q} P {zp(d)} {zacc(acc)} :=")
                     + f"\n  tc_cons {ta} {tb}\n")
        for j in range(forced - 1, -1, -1):
            nm = fresh()
            L.append(f"/-- Pair {d_in + j} forced. -/\n"
                     + wrap(f"theorem {nm} : TC {q} P {zp(d_in + j)} {zacc(acc_in + [(d_in + jj, 0) for jj in range(j)])} :=")
                     + f"\n  tc_same {th}\n")
            th = nm
        return th

    root = go(pl.tree)
    L.append(f"/-- The tree below pair 0's first row. -/\ntheorem tree : TC {q} P\n"
             "    (prs.map fun p => (p.1.map ((↑) : ℕ → ℤ), p.2.map ((↑) : ℕ → ℤ)))\n"
             f"    [rho0.map ((↑) : ℕ → ℤ)] := by\n  rw [prs_ok, p0_ok]\n  exact {root}\n")
    L.append(f"end {name}\n")
    L.append(f"/-- No SDS {row.key[4:-1]}: C9's orbits, the mod-{q} split, lattice closing. -/\n"
             f"theorem {name.lower()}_not_hasSDS : ¬ HasSDS (ZMod {v}) {row.k} ({row.lam} : ℤ) :=\n"
             f"  have := {name}.prime_q\n"
             f"  not_hasSDS_of_orbLat {name}.row_ok (s := ({row.s} : ℤ)) (by norm_num) {name}.w_ok\n"
             f"    {name}.tree\n")
    return "\n".join(L)


def est_seconds(row, pl):
    """Kernel and elaboration time of one row (calibrated on Part01, N592's profile, ProfRow)."""
    return 0.14e-3 * pl.ops + 0.11e-3 * row_ops(row, pl) + 0.5 * len(pl.closed) + 3


def build_row(rid, keys, prof):
    q = int(prof[rid]["q"])
    row = Row(rid, keys[rid]["key"], q)
    row.order_pairs()
    pl = Plan(row)
    pl.build()
    return row, pl


def write(folder, module, ids):
    keys = load_keys()
    prof = {r["id"]: r for r in csv.DictReader(open(ROOT / "scratch/w19/orb/profile.tsv"), delimiter="\t")}
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"{module}.lean"
    assert not out.exists(), f"{out} exists"
    parts, stats = [], []
    for rid in ids:
        row, pl = build_row(rid, keys, prof)
        parts.append(emit_row(row, pl, rid))
        stats.append(f"{rid} {row.key}: q = {row.q}, r = {row.r}, {len(pl.closed)} branches, "
                     f"{sum(c[7] for c in pl.closed)} search nodes, est. {est_seconds(row, pl):.0f} s")
        print(stats[-1], flush=True)
    head = (f"module\n\npublic import SignedDifferenceSets.OrbitLatticeSplit\n\n/-!\n# H136 rows: C9's orbit vector, "
            f"the mod-`q` split, lattice closing ({module})\n\n"
            "Each row: `row_ok` (C9's `t`, the orbits, the pairs' periods), one theorem per closed branch\n"
            "(`bc_of_branchOK` by `decide +kernel`), the tree joined by `tc_cons`/`tc_same`, then\n"
            "`not_hasSDS_of_orbLat`. Generated by `solver/orblatrows.py`.\n\n"
            + "\n".join(f"- {s}" for s in stats) + "\n-/\n\n@[expose] public section\n\n"
            f"namespace SignedDifferenceSets.{folder}.{module}\n\nopen OrbitLattice\n\n"
            "set_option maxRecDepth 100000\n"
            "-- one kernel check at a time\nset_option Elab.async false\n\n")
    text = head + "\n".join(parts) + f"\nend SignedDifferenceSets.{folder}.{module}\n"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    long_lines = [i for i, l in enumerate(text.splitlines()) if len(l) > 100]
    print(f"wrote {out} ({len(text)} bytes, {len(long_lines)} long lines)")


def branch_data(row, acc):
    """(B, C, lv, D, E0, bud, X) of the branch with rows `acc`, or None if over the cap."""
    pl = Plan(row)
    q, r = row.q, row.r
    rows = pl.acc_rows(acc)
    E = QS.rref(q, r, rows)
    Gm = QS.gamma(q, r, E)
    B, C = lll_weighted(Gm, row.w, row.W)
    lv, D, E0, bud = ldl_levels(B, row.w, row.W, row.s, row.k)
    nodes, ops, zl = enum(lv, bud, NODE_CAP)
    X = 1 << x_bits(row, B, C, lv, D, E0)
    return B, C, lv, D, E0, bud, X, zl


def branch_call(row, accs, B, C, lv, D, E0, X, okB, kk):
    return (f"branchOK {row.q} reps.length ((2 ^ {X.bit_length() - 1} : ℕ) : ℤ) {big(D)}\n"
            f"    {row.W} ({row.s} : ℤ) {kk} {big(E0)} w {okB}\n    {accs} {B} {C} {lv}")


def write_tests():
    """`Tests/OrbitLattice.lean`: the exists control (19, 10, 3) on ZMod 19 (q = 7): its orbit vector
    passes the leaf test and its branch's search reaches it; a closing branch with broken inputs."""
    out = ROOT / "lean" / "SignedDifferenceSets" / "Tests" / "OrbitLattice.lean"
    row = Row("ctrl", "SDS(19,10,3,[19])", 7)
    row.order_pairs()
    import itertools
    sols = [list(y) for y in itertools.product((-1, 0, 1), repeat=row.r) if Plan(row).valid(list(y))]
    assert sols, "no control set"
    y0 = sols[0]
    dot = lambda a, y: sum(x * z for x, z in zip(a, y)) % row.q
    if dot(row.prs[0][0], y0) != 0:
        y0 = [y0[row.nidx[c]] for c in range(row.r)]
    assert dot(row.prs[0][0], y0) == 0
    acc = [(0, 0)] + [(i, 0 if dot(row.prs[i][0], y0) == 0 else 1) for i in range(1, len(row.prs))]
    assert all(dot(row.prs[i][s], y0) == 0 for i, s in acc)
    B, C, lv, D, E0, bud, X, zl = branch_data(row, acc)
    found = [xs for xs in zl if [sum(xs[i] * B[i][c] for i in range(row.r)) for c in range(row.r)] == y0]
    assert found, "the control's vector is not reached"
    # a closing sibling: flip the last pair's side where y0 fails the other side
    k2 = next(i for i in range(len(row.prs) - 1, 0, -1)
              if dot(row.prs[i][1 - acc[i][1]], y0) != 0 and row.prs[i][0] != row.prs[i][1])
    acc2 = acc[:k2] + [(k2, 1 - acc[k2][1])]
    B2, C2, lv2, D2, E02, bud2, X2, zl2 = branch_data(row, acc2)
    assert all(not Plan(row).valid([sum(xs[i] * B2[i][c] for i in range(row.r)) for c in range(row.r)])
               for xs in zl2)
    okB = f"(okRow {row.v} ({row.lam} : ℤ) labs gs)"
    kk = f"(({row.k} : ℕ) : ℤ)"
    gs = [1]
    Bl = lambda M: lst([lst(b) for b in M])
    lvl = lambda L: lst([lvl_lit(x) for x in reversed(L)])
    Bbad = [list(b) for b in B2]
    Bbad[0][0] += 1
    Cbad = [list(c) for c in C2]
    Cbad[0][0] += 1
    lvbad = [list(L) for L in lv2]
    lvbad[0][3] += 1
    np_ = len(row.prs)
    t = f"""module

public import SignedDifferenceSets.OrbitLattice

/-!
# Tests for `OrbitLattice`

The exists control (19, 10, 3) on `ZMod 19` (q = 7, t = 7, {row.r} orbits): its orbit vector passes
the leaf test and the search of its branch reaches it (`branchOK` false); a closing branch checks,
and broken `B`, `C`, levels, base `X` and multiplier are refused. Generated by
`solver/orblatrows.py test`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OrbitLattice

open SignedDifferenceSets.OrbitLattice

set_option maxRecDepth 100000

/-- `7` is prime. -/
theorem prime_q : Fact (Nat.Prime 7) := ⟨by norm_num⟩

attribute [local instance] prime_q

/-- The orbits of `x ↦ 7 x`. -/
def labs : List ℕ := {lst(row.labs)}

/-- `y = 7^e · rep`. -/
def exps : List ℕ := {lst(row.exps)}

/-- The representatives. -/
def reps : List ℕ := {lst(row.reps)}

/-- The pairs' `f`. -/
def fls : List (List ℕ) := {lst([lst(f) for f in row.fls])}

/-- The pairs' periods. -/
def rhos : List (List ℕ) := {lst([lst(r) for r in row.rhos])}

/-- The orbit sizes. -/
def w : List ℤ := {lst(row.w)}

/-- Shifts tested at the leaves. -/
def gs : List ℕ := {lst(gs)}

"""
    for i in range(np_):
        t += f"/-- Pair {i}. -/\ndef z{i}a : List ℤ := {lst(row.prs[i][0])}\n\n"
        t += f"/-- Pair {i}. -/\ndef z{i}b : List ℤ := {lst(row.prs[i][1])}\n\n"
    prs_n = lst([f"({lst(a)}, {lst(b)})" for a, b in row.prs])
    t += f"""/-- The row data check. -/
example : ModQSplit.RowOK 19 10 (3 : ℤ) 7 7 labs exps reps fls rhos
    {wrap(prs_n, indent='      ')} := by
  decide +kernel

/-- A wrong multiplier is refused. -/
example : ¬ ModQSplit.RowOK 19 10 (3 : ℤ) 2 7 labs exps reps fls rhos
    {wrap(prs_n, indent='      ')} := by
  decide +kernel

/-- The orbit sizes. -/
example : wts reps.length labs = w := by decide +kernel

/-- The control's orbit vector passes the leaf test. -/
example : okFull w {kk} ({row.s} : ℤ) {okB}
    {lst(y0)} = true := by
  decide +kernel

/-- Its branch: the search reaches it, so the check fails. -/
example : {wrap(branch_call(row, zacc(acc), Bl(B), Bl(C), lvl(lv), D, E0, X, okB, kk), indent='      ')} = false := by
  decide +kernel

/-- A closing branch checks. -/
example : {wrap(branch_call(row, zacc(acc2), Bl(B2), Bl(C2), lvl(lv2), D2, E02, X2, okB, kk), indent='      ')} = true := by
  decide +kernel

/-- A broken basis entry is refused. -/
example : {wrap(branch_call(row, zacc(acc2), Bl(Bbad), Bl(C2), lvl(lv2), D2, E02, X2, okB, kk), indent='      ')} = false := by
  decide +kernel

/-- A broken `C` entry is refused. -/
example : {wrap(branch_call(row, zacc(acc2), Bl(B2), Bl(Cbad), lvl(lv2), D2, E02, X2, okB, kk), indent='      ')} = false := by
  decide +kernel

/-- A broken level weight is refused. -/
example : {wrap(branch_call(row, zacc(acc2), Bl(B2), Bl(C2), lvl(lvbad), D2, E02, X2, okB, kk), indent='      ')} = false := by
  decide +kernel

/-- A packing base too small for the bounds is refused. -/
example : {wrap(branch_call(row, zacc(acc2), Bl(B2), Bl(C2), lvl(lv2), D2, E02, 1 << 8, okB, kk), indent='      ')} = false := by
  decide +kernel

end SignedDifferenceSets.Tests.OrbitLattice
"""
    out.write_text(t, encoding="utf-8")
    print(f"wrote {out}: control y = {y0}, branch {acc} reaches it, sibling {acc2} closes "
          f"({len(zl2)} zero leaves); {sum(1 for l in t.splitlines() if len(l) > 100)} long lines")


def plan(ids):
    keys = load_keys()
    prof = {r["id"]: r for r in csv.DictReader(open(ROOT / "scratch/w19/orb/profile.tsv"), delimiter="\t")}
    for rid in ids:
        q = int(prof[rid]["q"])
        import time
        t0 = time.time()
        row = Row(rid, keys[rid]["key"], q)
        row.order_pairs()
        pl = Plan(row)
        pl.build()
        nodes = sum(c[7] for c in pl.closed)
        print(f"{rid}\t{row.key}\tq={q}\tr={row.r}\tpairs={len(row.prs)}\tlattices={len(pl.closed)}"
              f"\tnodes={nodes}\tops={pl.ops}\tmaxdepth={max(len(c[0]) for c in pl.closed)}"
              f"\tpy={time.time() - t0:.1f}s\trowops={row_ops(row, pl)}\test={est_seconds(row, pl):.0f}",
              flush=True)


def row_ops(row, pl):
    """Kernel ops of `RowOK` for the pairs the tree uses: periodPass, v·(4 f + r/2 + 6) per pair."""
    used = max(max(i for i, _ in c[0]) + 1 for c in pl.closed)
    return sum(row.v * (4 * len(row.fls[i]) + row.r // 2 + 6) for i in range(used))


if __name__ == "__main__":
    if sys.argv[1] == "plan":
        plan(sys.argv[2:])
    elif sys.argv[1] == "write":
        write(sys.argv[2], sys.argv[3], sys.argv[4:])
    elif sys.argv[1] == "test":
        write_tests()
