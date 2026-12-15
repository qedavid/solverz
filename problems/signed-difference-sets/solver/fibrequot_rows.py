"""F3's block program on a quotient Q x V (FibreQuot.lean): canonical levels, fibre searches, rows.

A quotient type `qs` of the Sylow p-part U (with p, a: m = p^a) has canonical classes (cyclic
quotients of Q, sorted by order then coefficients), canonical points (the elements of Q,
lexicographic) and per class the vectors r p^a eta (1_{w+P} - p [w]) read at the points' levels
(`clsTerm`).  Checks after level k: block sums over the cosets of H-perp for the subgroups H of the
dual whose classes are all placed (later vectors sum to 0 there), residues mod the largest M | N
dividing every later vector, and (full searches) the points themselves.  `go` (FibreQuot.go) is
mirrored here; its supports are the lists `Ls`, `Lp`; the cover is checked here and in Lean.

python fibrequot_rows.py canon QS P A K OUT.lean NAME      canonical levels + searches
python fibrequot_rows.py rows OUT.lean PART ID...          row files
"""
import itertools
import math
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fibreblock_rows as fb  # noqa: E402


# --- canonical quotient data -----------------------------------------------------------------

def canon_classes(qs, p):
    """Cyclic quotients Q -> Z_d as (d, c): c_i coefficients, d | c_i q_i; sorted by (d, c)."""
    qforms = [([0], q) for q in qs]
    return sorted(fb.classes(qforms, p))


def points(qs):
    return list(itertools.product(*[range(q) for q in qs]))


def level(c, x, d):
    return sum(ci * xi for ci, xi in zip(c, x)) % d


def cls_term(p, a, r, eta, Z, w):
    d = r * p
    if (p * (Z - w)) % d != 0:
        return 0
    return r * p ** a * (eta * (1 - p * (1 if (Z - w) % d == 0 else 0)))


def options(qs, p, a, cls):
    pts = points(qs)
    out = []
    for d, c in cls:
        r = d // p
        vs = set()
        for w in range(d):
            for eta in (1, -1):
                vs.add(tuple(cls_term(p, a, r, eta, level(c, x, d), w) for x in pts))
        out.append(sorted(vs))
    return out


def span(gens, qs):
    H = {tuple([0] * len(qs))}
    while True:
        new = {tuple((x + y) % q for x, y, q in zip(h, g, qs)) for h in H for g in gens} - H
        if not new:
            return frozenset(H)
        H |= new


def dual_elems(d, c, qs):
    """The characters of the class (d, c) as elements of the dual prod Z_{q_i}: chi_i = c_i q_i/d."""
    base = tuple((ci * q // d) % q for ci, q in zip(c, qs))
    return base


def checks(qs, p, a, cls, opts, K):
    """Checks after each level k < K (Lean indexing: after placing class k)."""
    N = math.prod(qs)
    pts = points(qs)
    E = math.lcm(*qs)
    gens = [dual_elems(d, c, qs) for d, c in cls]
    def pair(chi, x):
        return sum(ci * xi * (E // q) for ci, xi, q in zip(chi, x, qs)) % E
    subs = set()
    for rr in range(1, len(qs) + 2):
        for S in itertools.combinations(gens, rr):
            subs.add(span(S, qs))
    # class index of each dual element (up to the class's units)
    def cls_of(chi):
        for j, g in enumerate(gens):
            if span([g], qs) == span([chi], qs):
                return j
        return None
    out = [[] for _ in cls]
    for H in subs:
        incl = sorted({cls_of(h) for h in H if any(h)})
        key = [tuple(pair(h, x) for h in sorted(H)) for x in pts]
        ids = {}
        cos = [ids.setdefault(kk, len(ids)) for kk in key]
        if len(ids) == N:
            continue
        blocks = [[i for i in range(N) if cos[i] == b] for b in range(len(ids))]
        lvl = max(incl)
        if lvl < K:
            out[lvl].append(('blocks', blocks))
    for k in range(K):
        M = N
        while M > 1 and not all(x % M == 0 for j in range(k + 1, len(cls)) for v in opts[j] for x in v):
            M //= p
        if M > 1:
            out[k].append(('res', M))
    if K == len(cls):
        out[K - 1].append(('pts',))
    # verify kills
    for k in range(len(cls)):
        for ch in out[k]:
            for j in range(k + 1, len(cls)):
                for v in opts[j]:
                    if ch[0] == 'blocks':
                        assert all(sum(v[i] for i in b) == 0 for b in ch[1]), (k, j)
                    elif ch[0] == 'pts':
                        assert False, (k, j)
                    else:
                        assert all(x % ch[1] == 0 for x in v), (k, j)
    return out


def residue_data(qs, p, a, cls, K):
    """Residue mode: the first K classes (all others 0 mod N); points: one per distinct column of
    residues mod N of the K classes' vectors; options: residues in [0, N), deduplicated."""
    N = math.prod(qs)
    full = options(qs, p, a, cls)
    for j in range(K, len(cls)):
        assert all(x % N == 0 for v in full[j] for x in v)
    cols = {}
    for i in range(N):
        col = tuple(v[i] % N for j in range(K) for v in full[j])
        cols.setdefault(col, i)
    idx = sorted(cols.values())
    opts = []
    for j in range(len(cls)):
        opts.append(sorted({tuple(v[i] % N for i in idx) for v in full[j]}))
    chks = [[] for _ in cls]
    for k in range(K):
        M = N
        while M > 1 and not all(x % M == 0 for j in range(k + 1, len(cls)) for v in opts[j] for x in v):
            M //= p
        if M > 1:
            chks[k].append(('res', M))
    return idx, opts, chks


def ok(ch, acc, N, W):
    if ch[0] == 'pts':
        return all(x % N == 0 and abs(x) <= N * W for x in acc)
    if ch[0] == 'blocks':
        for b in ch[1]:
            s = sum(acc[i] for i in b)
            if s % N or abs(s) > N * W * len(b):
                return False
        return True
    return all(x % ch[1] == 0 for x in acc)


def search(N, W, opts, chks, K, J, t):
    """Mirror of FibreQuot.go: returns (nodes, supports as tuples of bools of length J)."""
    sup = set()
    nodes = 0
    n = len(opts[0][0])
    def rec(k, acc, S):
        nonlocal nodes
        nodes += 1
        if k == J:
            sup.add(tuple(S)); return
        if k >= K:
            rec(k + 1, acc, S + [False]); return
        if all(ok(ch, acc, N, W) for ch in chks[k]):
            rec(k + 1, acc, S + [False])
        for v in opts[k]:
            acc2 = tuple(x + y for x, y in zip(acc, v))
            if all(ok(ch, acc2, N, W) for ch in chks[k]):
                rec(k + 1, acc2, S + [True])
    rec(0, tuple([t] * n), [])
    return nodes, sorted(sup)


def evals(N, W, opts, chks, K, J, k, acc):
    """Child evaluations (vector additions + checks) of go below a node at level k."""
    if k >= K:
        return 0
    tot = 1 + len(opts[k])
    if all(ok(ch, acc, N, W) for ch in chks[k]):
        tot += evals(N, W, opts, chks, K, J, k + 1, acc)
    for v in opts[k]:
        acc2 = tuple(x + y for x, y in zip(acc, v))
        if all(ok(ch, acc2, N, W) for ch in chks[k]):
            tot += evals(N, W, opts, chks, K, J, k + 1, acc2)
    return tot


def frontier(N, W, opts, chks, K, d, t):
    """The nodes of go at depth d (reversed support, sum) that pass the checks above them."""
    n = len(opts[0][0])
    out = []
    def rec(k, acc, sup):
        if k == d:
            out.append((tuple(sup), acc)); return
        if all(ok(ch, acc, N, W) for ch in chks[k]):
            rec(k + 1, acc, [False] + sup)
        for v in opts[k]:
            acc2 = tuple(x + y for x, y in zip(acc, v))
            if all(ok(ch, acc2, N, W) for ch in chks[k]):
                rec(k + 1, acc2, [True] + sup)
    rec(0, tuple([t] * n), [])
    return out


def cover_none(E, Ls, Lp, np_):
    def bsub(v, w):
        return tuple(x and not y for x, y in zip(v, w))
    def nopart(rem, k):
        if k == 0:
            return any(rem)
        return all(any(bsub(S, rem)) or nopart(bsub(rem, S), k - 1) for S in Lp)
    return all(nopart(bsub(E, S0), np_) for S0 in Ls)


# --- Lean output -----------------------------------------------------------------------------

def ll(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def lb(xs):
    return "[" + ", ".join("true" if x else "false" for x in xs) + "]"


def lean_chk(ch):
    if ch[0] == 'pts':
        return ".pts"
    if ch[0] == 'blocks':
        return ".blocks " + ll([ll(b) for b in ch[1]])
    return f".res {ch[1]}"


def lean_lvls(name, opts, chks, K, doc):
    lines = [f"/-- {doc} -/", f"def {name} : List FibreQuot.Lvl := ["]
    J = len(opts)
    for j in range(J):
        free = "true" if j >= K else "false"
        o = ll([ll(v) for v in opts[j]])
        c = ll([lean_chk(ch) for ch in chks[j]]) if j < K else "[]"
        sep = "," if j + 1 < J else "]"
        lines.append(f"  ⟨{free}, {o},\n    {c}⟩{sep}")
    return "\n".join(lines)


def wrap(s, width=100, indent="    "):
    """Break a long Lean list line at commas."""
    out = []
    for line in s.split("\n"):
        while len(line) > width:
            cut = line.rfind(", ", 0, width - 1)
            if cut <= len(indent):
                break
            out.append(line[:cut + 1])
            line = indent + line[cut + 2:]
        out.append(line)
    return "\n".join(out)




# --- rows ------------------------------------------------------------------------------------

ROWS = [
    # id, ms, k, lam, Q-forms (G -> Q), V-forms (rho), K enumerated classes, i (2^i = -1 on V)
    ("N8744", [2, 2, 48], 72, 8, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 3)], 5, 1),
    ("N8748", [4, 48], 72, 8, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 3)], 5, 1),
    ("N8788", [2, 2, 48], 80, 16, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 3)], 5, 1),
    ("N8792", [4, 48], 80, 16, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 3)], 5, 1),
    ("N27086", [2, 2, 80], 80, 16, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 5)], 5, 2),
    ("N27090", [4, 80], 80, 16, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 5)], 5, 2),
    ("N40204", [2, 2, 2, 48], 68, 4, [([0, 0, 0, 1], 16), ([1, 0, 0, 0], 2)],
     [([0, 0, 0, 1], 3)], 5, 1),
    ("N40208", [2, 4, 48], 68, 4, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 3)], 5, 1),
    ("N40213", [8, 48], 68, 4, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 3)], 5, 1),
    ("N40219", [2, 2, 2, 48], 72, 8, [([0, 0, 0, 1], 16), ([1, 0, 0, 0], 2)],
     [([0, 0, 0, 1], 3)], 5, 1),
    ("N40223", [2, 4, 48], 72, 8, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 3)], 5, 1),
    ("N40228", [8, 48], 72, 8, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 3)], 5, 1),
    ("N41149", [2, 2, 2, 48], 344, 280, [([0, 0, 0, 1], 16), ([1, 0, 0, 0], 2)],
     [([0, 0, 0, 1], 3)], 5, 1),
    ("N41153", [2, 4, 48], 344, 280, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 3)], 5, 1),
    ("N41158", [8, 48], 344, 280, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 3)], 5, 1),
    ("N8843", [2, 2, 48], 120, 56, [([0, 0, 1], 16), ([1, 0, 0], 2)], [([0, 0, 1], 3)], 9, 1),
    ("N8847", [4, 48], 120, 56, [([0, 1], 16), ([1, 0], 2)], [([0, 1], 3)], 9, 1),
    ("N41239", [2, 2, 2, 48], 368, 112, [([0, 0, 0, 1], 16), ([1, 0, 0, 0], 2)],
     [([0, 0, 0, 1], 3)], 9, 1),
    ("N27087", [2, 4, 40], 80, 16, [([0, 0, 1], 8), ([0, 1, 0], 4)], [([0, 0, 1], 5)], 9, 2, "res"),
    ("N27091", [8, 40], 80, 16, [([0, 1], 8), ([1, 0], 4)], [([0, 1], 5)], 9, 2, "res"),
    ("N9050", [2, 2, 2, 24], 184, 120, [([0, 0, 0, 1], 8), ([1, 0, 0, 0], 2), ([0, 1, 0, 0], 2)],
     [([0, 0, 0, 1], 3)], 14, 1),
]


def row_params(rid):
    for r in ROWS:
        if r[0] != rid:
            continue
        rid, ms, k, lam, qf, vf, K, i = r[:8]
        mode = r[8] if len(r) > 8 else "exact"
        v = math.prod(ms)
        m = math.isqrt(k - lam)
        p = min(q for q in range(2, m + 1) if m % q == 0)
        a = round(math.log(m, p))
        assert p ** a == m and m * m == k - lam
        s = math.isqrt(k + lam * (v - 1))
        assert s * s == k + lam * (v - 1)
        qs = [q for _, q in qf]
        oV = math.prod(md for _, md in vf)
        U = 1
        for x in ms:
            while x % p == 0:
                x //= p
                U *= p
        N = math.prod(qs)
        cases = []
        for eps in (1, -1):
            if (s - eps * m) % oV == 0:
                b = (s - eps * m) // oV
                cases.append((eps, b + eps * m, b))
        return dict(id=rid, ms=ms, k=k, lam=lam, qf=qf, vf=vf, K=K, i=i, v=v, m=m, p=p, a=a,
                    s=s, qs=qs, oV=oV, N=N, W=U // N, cases=cases, mode=mode)
    raise KeyError(rid)


def canon_name(qs, a, K, mode="exact"):
    return "Q" + "x".join(str(q) for q in qs) + f"a{a}" + ("R" if mode == "res" else "K") + f"{K}"


def class_data(ms, qf, vf, p, cls):
    """ClsData entries (r, form, preimages) for the canonical classes, in canonical order."""
    out = []
    for d, c in cls:
        form = fb.forms_of_class(c, qf, ms, d)
        pre = fb.preimages(ms, [(form, d)] + list(vf))
        assert pre is not None
        out.append((d // p, form, pre))
    return out


def row_points(ms, qf, vf, qs):
    """For each canonical point of Q, an element of ker rho mapping onto it."""
    want = {}
    for x in fb.elems(ms):
        if any(fb.ev(f, x, md) for f, md in vf):
            continue
        want.setdefault(tuple(fb.ev(f, x, md) for f, md in qf), list(x))
    return [want[q] for q in points(qs)]


def canon_module(qs, p, a, K0, needs, mode="exact"):
    """needs: 'go' {(K, W): {t}}, 'cov' {(K, W, ts, tp, np)}."""
    name = canon_name(qs, a, K0, mode)
    N = math.prod(qs)
    cls = canon_classes(qs, p)
    if mode == "res":
        idx, opts, rchks = residue_data(qs, p, a, cls, K0)
    else:
        opts = options(qs, p, a, cls)
        idx = list(range(N))
    Ks = sorted({K for K, W in needs['go']})
    qname = " × ".join(f"ZMod {q}" for q in qs)
    out = [f"""module

public import SignedDifferenceSets.FibreQuot

/-!
# The quotient `{qname}` at `m = {p}^{a}` (F3's block program)

Canonical data for `FibreQuot`: the {len(cls)} classes (cyclic quotients, by order), {len(idx)} points of
`Q` ({"one per residue pattern, " if mode == "res" else ""}lexicographic), each class's vectors
`r {p}^{a} η (1_{{w + P}} − {p} [w])`{" reduced mod " + str(N) if mode == "res" else ""} and the checks after each level;
levels from `K` on are free. Each `go…` lemma is a fibre search (`N = {N}`, bound `W`, fibre sum
`t`), its supports the list `L…`; `cov…` checks that no special and `np` plain supports
partition the enumerated classes. Generated by `solver/fibrequot_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreQuotRows.{name}

open FibreQuot
"""]
    E, lv = {}, {}
    for K in Ks:
        chks = rchks if mode == "res" else checks(qs, p, a, cls, opts, K)
        lv[K] = chks
        doc = f"The levels, the first {K} enumerated."
        out.append("\n" + wrap(lean_lvls(f"lv{K}", opts, chks, K, doc)) + "\n")
        out.append(f"""
theorem lvsOk_lv{K} : lvsOk {N} lv{K} = true := by decide +kernel

theorem suffixFree_lv{K} : suffixFree lv{K} = true := by decide +kernel
""" + (f"""
theorem resOnly_lv{K} : resOnly lv{K} = true := by decide +kernel
""" if mode == "res" else ""))
        E[K] = [j < K for j in range(len(cls))]
    sups = {}
    for (K, W), ts in sorted(needs['go'].items()):
        for t in sorted(ts):
            nodes, sup = search(N, W, opts, lv[K], K, len(cls), t % N if mode == "res" else t)
            sups[(K, W, t)] = sup
            print(f"{name} K={K} W={W} t={t}: {nodes} nodes, {len(sup)} supports", flush=True)
            Ls = wrap("[" + ",\n    ".join(lb(x) for x in sup) + "]")
            out.append(f"""
/-- The supports of a fibre with sum `{t}` (`K = {K}`, `W = {W}`). -/
def L{K}w{W}t{t} : List (List Bool) :=
  {Ls}

/-- The fibre search: sum `{t}`, `W = {W}` ({nodes} nodes). -/
theorem go{K}w{W}t{t} (t : ℤ) (ht : t = {t if mode != "res" else t % N}) :
    go {N} {W} L{K}w{W}t{t} lv{K} (List.replicate {len(idx)} t) [] = true := by
  subst ht; decide +kernel
""")
    for (K, W, ts, tp, np_) in sorted(needs['cov']):
        assert cover_none(E[K], sups[(K, W, ts)], sups[(K, W, tp)], np_)
        out.append(f"""
theorem cov{K}w{W}t{ts}t{tp}n{np_} :
    coverNone (lv{K}.map fun l => !l.free) L{K}w{W}t{ts} L{K}w{W}t{tp} {np_} = true := by
  decide +kernel
""")
    out.append(f"\nend SignedDifferenceSets.FibreQuotRows.{name}\n")
    return "".join(out)


def gname(ms):
    return " × ".join(f"ZMod {m}" for m in ms)


def row_lean(rid):
    P = row_params(rid)
    ms, qf, vf, p, a, K, W, N = P['ms'], P['qf'], P['vf'], P['p'], P['a'], P['K'], P['W'], P['N']
    cls = canon_classes(P['qs'], p)
    ent = class_data(ms, qf, vf, p, cls)
    pts = row_points(ms, qf, vf, P['qs'])
    mode = P['mode']
    if mode == "res":
        idx, _, _ = residue_data(P['qs'], p, a, cls, K)
        pts = [pts[i] for i in idx]
    n = len(pts)
    vA = [f for f, _ in vf]
    vP = fb.preimages(ms, vf)
    cname = canon_name(P['qs'], a, K, mode)
    thm = "not_hasSDS_of_quotRes" if mode == "res" else "not_hasSDS_of_quot"
    resarg = f" {cname}.resOnly_lv{K}" if mode == "res" else ""
    np_ = P['oV'] - 1
    oV = P['oV']
    data = [f"/-- The {len(ent)} classes of `Q`. -/",
            f"def data : Fin {len(ent)} → FibreBlock.ClsData := !["]
    for j, (r, form, pre) in enumerate(ent):
        sep = "," if j + 1 < len(ent) else "]"
        A = ll([ll(form)] + [ll(f) for f in vA])
        data.append(f"  ⟨{r}, {A}, {ll([ll(x) for x in pre])}⟩{sep}")
    data = wrap("\n".join(data))
    ptsl = wrap("def pts : List (List ℕ) :=\n  [" + ", ".join(ll(x) for x in pts) + "]")
    branches = []
    for eps in (1, -1):
        c = [x for x in P['cases'] if x[0] == eps]
        if not c:
            branches.append("  · exfalso; omega")
        else:
            _, ts, tp = c[0]
            branches.append(
                f"  · exact ⟨_, _, {cname}.go{K}w{W}t{ts} _ (by omega),\n"
                f"      {cname}.go{K}w{W}t{tp} _ (by omega), {cname}.cov{K}w{W}t{ts}t{tp}n{np_}⟩")
    br = "\n".join(branches)
    return f"""
/-! ### {rid}: no ({P['v']}, {P['k']}, {P['lam']}) SDS in {gname(ms)} -/

namespace {rid}

{data}

/-- The classes pass their checks. -/
theorem ok : ∀ j, (data j).Ok {ll(ms)} {oV} [] [{ll(vA[0])}] {p} := by decide +kernel

/-- Preimages in `ker ρ` of the points of `Q`. -/
{ptsl}

/-- {rid}: no SDS ({P['v']}, {P['k']}, {P['lam']}) in `{gname(ms)}`. -/
theorem not_hasSDS : ¬ HasSDS ({gname(ms)}) {P['k']} {P['lam']} := by
  refine {thm} (ms := {ll(ms)}) (p := {p}) (a := {a}) (i := {P['i']}) (n := {n})
    (np := {np_}) (N := {N}) (W := {W}) data [{ll(vA[0])}] [{ll(vP[0])}] (by decide) (by decide)
    ok (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel) pts rfl (by decide +kernel) {cname}.lv{K} rfl {cname}.lvsOk_lv{K}
    {cname}.suffixFree_lv{K}{resarg} (by decide +kernel)
    (by rw [card_zmod]; exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    (by rw [card_zmod]; norm_num) (by rw [card_zmod]) ?_
  intro s b ε hs hε hb hs0
  rw [Grp.card_eq, show ({ll(ms)} : List ℕ).prod = {P['v']} from rfl] at hs
  rw [card_zmod] at hb
  have hs' : s = {P['s']} := root hs0 (by norm_num) hs (by norm_num)
  subst hs'
  have hq : ((({p} ^ {a} : ℕ)) : ℤ) = {P['m']} := by norm_num
  rw [hq] at hb ⊢
  push_cast at hb
  rcases hε with rfl | rfl
{br}

end {rid}
"""


def rows_module(part, rids):
    P0 = [row_params(r) for r in rids]
    cnames = sorted({canon_name(P['qs'], P['a'], P['K'], P['mode']) for P in P0})
    imports = "\n".join(f"public import SignedDifferenceSets.FibreQuotRows.{c}" for c in cnames)
    ids = ", ".join(rids)
    head = f"""module

{imports}

/-!
# F3's block program on a quotient: rows {ids}

Each row's Sylow `2`-part `U` maps onto `Q`, `V = ZMod |V|` (`2` self-conjugate there); the classes
are the cyclic quotients of `Q` (bracket `|Q| [Q-image = 0]` on `ker ρ`, `decide +kernel`), the
points preimages in `ker ρ` of `Q`'s elements; the fibre searches and covers are shared
(`FibreQuotRows.Q…`, `not_hasSDS_of_quot`). Generated by `solver/fibrequot_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreQuotRows.{part}

open FibreQuot

theorem card_zmod {{v : ℕ}} [NeZero v] : Fintype.card (Grp [v]) = v := ZMod.card v

/-- The non-negative root. -/
theorem root {{s S c : ℤ}} (hs0 : 0 ≤ s) (hS : 0 ≤ S) (h : s ^ 2 = c) (hc : c = S ^ 2) : s = S :=
  (sq_eq_sq₀ hs0 hS).1 (h.trans hc)
"""
    body = "".join(row_lean(r) for r in rids)
    return head + body + f"\nend SignedDifferenceSets.FibreQuotRows.{part}\n"


def needs_of(rids):
    out = {}
    for rid in rids:
        P = row_params(rid)
        nd = out.setdefault((tuple(P['qs']), P['p'], P['a'], P['K'], P['mode']),
                            {'go': {}, 'cov': set()})
        for eps, ts, tp in P['cases']:
            nd['go'].setdefault((P['K'], P['W']), set()).update([ts, tp])
            nd['cov'].add((P['K'], P['W'], ts, tp, P['oV'] - 1))
    return out


# --- tests -------------------------------------------------------------------------------------

TEST_SET = "-00+000+-++0+++00+0000+++0000+0++0++0+000++0+0++"   # N320, SDS(48,24,8) on [2,2,12]


def set_supports(ms, qf, vf, qs, p, D):
    """Owner fibre of each canonical class for the set D (characters, floating point)."""
    import cmath
    cls = canon_classes(qs, p)
    E = math.lcm(*qs)
    tot = sum(D)
    if tot < 0:
        D = [-x for x in D]
    oV = math.prod(md for _, md in vf)
    g = {}
    for idx, x in enumerate(itertools.product(*[range(m) for m in ms])):
        q = tuple(fb.ev(f, x, md) for f, md in qf)
        v = fb.ev(vf[0][0], x, vf[0][1])
        g[(q, v)] = g.get((q, v), 0) + D[idx]
    owners = []
    for d, c in cls:
        hit = []
        for v in range(oV):
            z = sum(g.get((q, v), 0) * cmath.exp(2j * math.pi * level(c, q, d) / d) for q in points(qs))
            if abs(z) > 0.5:
                hit.append(v)
        assert len(hit) == 1, hit
        owners.append(hit[0])
    sums = [sum(g.get((q, v), 0) for q in points(qs)) for v in range(oV)]
    return owners, sums


def test_module():
    ms, qf, vf, qs, p, a = [2, 2, 12], [([0, 0, 1], 4), ([1, 0, 0], 2)], [([0, 0, 1], 3)], [4, 2], 2, 2
    D = [1 if ch == '+' else -1 if ch == '-' else 0 for ch in TEST_SET]
    owners, sums = set_supports(ms, qf, vf, qs, p, D)
    N = math.prod(qs); W = 16 // N
    cls = canon_classes(qs, p)
    J = len(cls)
    opts = options(qs, p, a, cls)
    chks = checks(qs, p, a, cls, opts, J)
    E = [True] * J
    ts, tp = 4, 8
    special = [v for v in range(3) if sums[v] == ts]
    assert len(special) == 1 and all(sums[v] == tp for v in range(3) if v != special[0]), sums
    _, Ls = search(N, W, opts, chks, J, J, ts)
    _, Lp = search(N, W, opts, chks, J, J, tp)
    assert not cover_none(E, Ls, Lp, 2)
    S = [tuple(owners[j] == v for j in range(J)) for v in range(3)]
    s0 = S[special[0]]
    sp = [S[v] for v in range(3) if v != special[0]]
    assert s0 in Ls and all(x in Lp for x in sp)
    # broken levels: the first level's block check moved before... (a check a later class changes)
    bad = [list(c) for c in chks]
    bad[0] = bad[0] + [('blocks', [[i] for i in range(N)])]
    lvls = wrap(lean_lvls("lv", opts, chks, J, "The levels of `Q = ZMod 4 × ZMod 2`, all enumerated."))
    lvb = wrap(lean_lvls("lvBroken", opts, bad, J,
                         "Broken: a pointwise check after the first level, which later classes change."))
    Lsl = wrap("[" + ",\n    ".join(lb(x) for x in Ls) + "]")
    Lpl = wrap("[" + ",\n    ".join(lb(x) for x in Lp) + "]")
    return f"""module

public import SignedDifferenceSets.FibreQuot

/-!
# Tests for `FibreQuot`

Control: N320, the known SDS (48, 24, 8) on `ZMod 2 × ZMod 2 × ZMod 12`,
`{TEST_SET}`,
`m = 4`, `V = ZMod 3`, quotient `Q = ZMod 4 × ZMod 2` of `U` (`W = 2`), fibre sums `(4, 8, 8)`.
The searches pass, a cover exists (`coverNone` is `false`: the method does not refute a row that
has a set), and the set's own supports (owner fibres read off by characters in
`solver/fibrequot_rows.py`) are listed. Refused: a support list missing the
set's plain support, and a check placed where later classes change it (`lvsOk`). Generated by
`solver/fibrequot_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.FibreQuot

open SignedDifferenceSets.FibreQuot

{lvls}

theorem lvsOk_lv : lvsOk {N} lv = true := by decide +kernel

theorem suffixFree_lv : suffixFree lv = true := by decide +kernel

/-- The supports of a fibre with sum `4`. -/
def Ls : List (List Bool) :=
  {Lsl}

/-- The supports of a fibre with sum `8`. -/
def Lp : List (List Bool) :=
  {Lpl}

theorem go_s : go {N} {W} Ls lv (List.replicate {N} 4) [] = true := by decide +kernel

theorem go_p : go {N} {W} Lp lv (List.replicate {N} 8) [] = true := by decide +kernel

/-- Control: the row of a known set is not refuted. -/
theorem cover_exists : coverNone (lv.map fun l => !l.free) Ls Lp 2 = false := by decide +kernel

/-- The set's supports (special fibre, two plain fibres) are listed. -/
theorem set_supports : {lb(s0)} ∈ Ls ∧
    {lb(sp[0])} ∈ Lp ∧ {lb(sp[1])} ∈ Lp := by decide

/-- Refused: without the first plain support of the set the search fails. -/
theorem go_broken :
    go {N} {W} (Lp.erase {lb(sp[0])}) lv (List.replicate {N} 8) [] = false := by
  decide +kernel

{lvb}

/-- Refused: a check that later classes change. -/
theorem lvsOk_broken : lvsOk {N} lvBroken = false := by decide +kernel

end SignedDifferenceSets.Tests.FibreQuot
"""


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "canon":
        outdir = sys.argv[2]
        for (qs, p, a, K, mode), nd in needs_of(sys.argv[3:]).items():
            path = os.path.join(outdir, canon_name(qs, a, K, mode) + ".lean")
            open(path, "w", encoding="utf-8").write(canon_module(list(qs), p, a, K, nd, mode))
            print("wrote", path)
    elif mode == "rows":
        path, part = sys.argv[2], sys.argv[3]
        open(path, "w", encoding="utf-8").write(rows_module(part, sys.argv[4:]))
        print("wrote", path)
    elif mode == "test":
        open(sys.argv[2], "w", encoding="utf-8").write(test_module())
        print("wrote", sys.argv[2])
    elif mode == "probe":
        qs = [int(x) for x in sys.argv[2].split(",")]
        p, a, K, W = map(int, sys.argv[3:7])
        ts = [int(x) for x in sys.argv[7].split(",")]
        np_ = int(sys.argv[8])
        cls = canon_classes(qs, p)
        opts = options(qs, p, a, cls)
        chks = checks(qs, p, a, cls, opts, K)
        N = math.prod(qs)
        E = [j < K for j in range(len(cls))]
        res = {}
        for t in ts:
            nodes, sup = search(N, W, opts, chks, K, len(cls), t)
            res[t] = sup
            print("t", t, "nodes", nodes, "supports", len(sup))
        print("cover none", cover_none(E, res[ts[0]], res[ts[1]], np_))
